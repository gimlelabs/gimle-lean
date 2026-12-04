/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Streams.Majorant
public import GimleLean.Streams.AnalyticField
public import GimleLean.Streams.Window
public import GimleLean.Streams.ColeHopfWindow
public import GimleLean.Streams.Burgers
public import GimleLean.Streams.AnalyticHeat
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Cole–Hopf: a certified truncation of a Burgers stream

The formal Burgers series from a polynomial profile diverges, but Cole–Hopf
writes a Burgers stream as a quotient of heat streams: if `φ` solves
`D_t φ = ν D_x² φ` then `u = −2ν · D_x φ · φ⁻¹` solves
`D_t u = −u·D_x u + ν D_x² u`. For an exponential-sum profile `φ(0, x)` the
heat stream has an explicit coefficient majorant (as in `AnalyticHeat`, now
with viscosity), the majorant calculus of `Majorant` carries it through the
derivative, the inverse and the product, and `Tail` turns the result into a
uniform truncation bound on a box. Everything is in the OGF reading.

Nothing here is about the real Burgers equation: the analytic field is that
of this series on this box, and the bound is deliberately loose (factorials
are dropped, the inverse and the product each cost a factor of the radii).
The analytic-field section identifies that field: the heat stream of an
exponential sum sums to `Σ cᵢ e^(ν aᵢ² t + aᵢ x)` everywhere, and on a box
inside the front's radii the front's field is
`−2ν (Σ cᵢ aᵢ e^(…)) / (Σ cᵢ e^(…))` (`analyticField_front`), by
`AnalyticField`'s product and inverse rules.

Two results are Atlas's, read in this vocabulary rather than proved again.
The Cole–Hopf identity `quotient_pde` is `MvPowerSeries.pderiv_coleHopf_of_heat`
(the OGF derivative is formal differentiation), and the convergence of one
exponential heat stream, `hasSum_heatSeries_pow`, is
`MvPowerSeries.ColeHopf.hasSum_exponentialSeries₂`. The last section shows the
heat stream and the front of an exponential sum are Atlas's exponential heat
series and its Cole–Hopf transform, so a checked inverse table gives their
window coefficients (`ColeHopfWindow`).

Atlas's `ColeHopfSolution` and `ExponentialColeHopf` also develop formal heat
and Burgers uniqueness, the Cole–Hopf solution and truncation bounds for
exponential fronts, over `MvPowerSeries` with their own majorant notion. The
statements here are kept because they are stated for coefficient streams in
either basis and the `Majorant`/`Tail` vocabulary that stream certificates
use; they are not yet derived from Atlas's.

-/

@[expose] public section

namespace GimleLean.Streams.ColeHopf

open MvPowerSeries
open GimleLean.Streams.AnalyticHeat (expSum expSumFits expSumWeight)
open GimleLean.Streams.ColeHopfWindow (heatCoeff WindowIdentity frontWindow windowSpread frontValue)

/-! ## The heat stream with viscosity -/

/-- OGF coefficients of the heat stream `D_t φ = ν D_x² φ` from the profile with
raw EGF coefficients `g`: `ν^n g_(k+2n) / (n!·k!)` at `(n, k)`. -/
noncomputable def heatSeries (ν : ℚ) (g : ℕ → ℚ) : Stream 2 :=
  fun α => ν ^ α 0 * g (α 1 + 2 * α 0) / factorial α

/-- Its coefficient. -/
theorem coeff_heatSeries (ν : ℚ) (g : ℕ → ℚ) (α : Index 2) :
    coeff α (heatSeries ν g) = ν ^ α 0 * g (α 1 + 2 * α 0) / factorial α := rfl

private theorem factorial_two (α : Index 2) :
    factorial α = ((α 0).factorial : ℚ) * ((α 1).factorial : ℚ) := by
  simp [factorial, Fin.prod_univ_two]

/-- The viscous heat equation, coefficient by coefficient. -/
theorem heatSeries_pde (ν : ℚ) (g : ℕ → ℚ) :
    ogfD 0 (heatSeries ν g) = C ν * ogfD 1 (ogfD 1 (heatSeries ν g)) := by
  ext α
  rw [coeff_C_mul, coeff_ogfD, coeff_ogfD, ogfD_apply]
  simp only [heatSeries, Finsupp.update_apply, ite_true, show ((1 : Fin 2) = 0) = False by decide,
    show ((0 : Fin 2) = 1) = False by decide, ite_false, factorial_two]
  rw [show α 1 + 2 * (α 0 + 1) = α 1 + 1 + 1 + 2 * α 0 by ring]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have h0 : ((α 0).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : ((α 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- Differentiating along `x` shifts the profile: `D_x φ` is the heat stream of `g_(j+1)`. -/
theorem ogfD_heatSeries (ν : ℚ) (g : ℕ → ℚ) :
    ogfD 1 (heatSeries ν g) = heatSeries ν fun j => g (j + 1) := by
  ext α
  rw [coeff_ogfD, coeff_heatSeries]
  simp only [heatSeries, Finsupp.update_apply, ite_true, show ((0 : Fin 2) = 1) = False by decide,
    ite_false, factorial_two]
  rw [show α 1 + 1 + 2 * α 0 = α 1 + 2 * α 0 + 1 by ring]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h0 : ((α 0).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : ((α 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- The constant term is the profile's value at `0`. -/
theorem constantCoeff_heatSeries (ν : ℚ) (g : ℕ → ℚ) : constantCoeff (heatSeries ν g) = g 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_heatSeries]
  simp [factorial]

/-! ## Majorants of the heat stream -/

/-- The radii `[ρ²/ν, ρ]` of the viscous heat majorant. -/
def heatRadii (ν ρ : ℚ) : Fin 2 → ℚ := ![ρ ^ 2 / ν, ρ]

/-- Positive radii need `ν > 0`. -/
theorem heatRadii_pos {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) (i : Fin 2) : 0 < heatRadii ν ρ i := by
  fin_cases i <;> simp [heatRadii] <;> positivity

/-- The weight of the heat radii at `(n, k)` is `ν^n ρ^(−(k+2n))`. -/
theorem radiiWeight_heatRadii {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) (α : Index 2) :
    radiiWeight (heatRadii ν ρ) α = ν ^ α 0 * (ρ ^ (α 1 + 2 * α 0))⁻¹ := by
  unfold radiiWeight heatRadii
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have := hν.ne'
  have := hρ.ne'
  rw [div_pow, inv_div, pow_add, pow_mul]
  field_simp

/-- A profile bound that is only required from degree `j₀` on. -/
def ProfileBoundFrom (g : ℕ → ℚ) (j₀ : ℕ) (M ρ : ℚ) : Prop :=
  ∀ j, j₀ ≤ j → |g j| ≤ M * (ρ ^ j)⁻¹

/-- **Majorant transfer with viscosity.** Coefficients of degree at least `j₀`
in the profile control the stream at every index with `k + 2n ≥ j₀`. -/
theorem abs_coeff_heatSeries_le {ν ρ M : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) {g : ℕ → ℚ}
    {j₀ : ℕ} (bound : ProfileBoundFrom g j₀ M ρ) (α : Index 2)
    (hα : j₀ ≤ α 1 + 2 * α 0) :
    |coeff α (heatSeries ν g)| ≤ M * radiiWeight (heatRadii ν ρ) α := by
  rw [coeff_heatSeries, radiiWeight_heatRadii hν hρ, abs_div, abs_mul, abs_pow, abs_of_pos hν]
  have fact : (1 : ℚ) ≤ factorial α := by
    rw [factorial_two]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [abs_of_pos (a := factorial α) (by linarith)]
  calc ν ^ α 0 * |g (α 1 + 2 * α 0)| / factorial α ≤ ν ^ α 0 * |g (α 1 + 2 * α 0)| :=
        div_le_self (by positivity) fact
    _ ≤ ν ^ α 0 * (M * (ρ ^ (α 1 + 2 * α 0))⁻¹) :=
        mul_le_mul_of_nonneg_left (bound _ hα) (by positivity)
    _ = M * (ν ^ α 0 * (ρ ^ (α 1 + 2 * α 0))⁻¹) := by ring

/-- **Majorant transfer with viscosity.** The factorials are dropped, as in
`AnalyticHeat.majorizes_stream`; `ν^n` is absorbed into the `t`-radius `ρ²/ν`. -/
theorem majorizes_heatSeries {ν ρ M : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) (hM : 0 ≤ M) {g : ℕ → ℚ}
    (bound : ProfileBoundFrom g 0 M ρ) :
    Majorizes .ogf (heatSeries ν g) ⟨M, heatRadii ν ρ, hM, heatRadii_pos hν hρ⟩ := by
  rw [majorizes_ogf_iff]
  exact fun α => abs_coeff_heatSeries_le hν hρ bound α (Nat.zero_le _)

/-- Every index but `0` reads a profile coefficient of degree at least `1`. -/
theorem rest_heatSeries {ν ρ M : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) {g : ℕ → ℚ}
    (bound : ProfileBoundFrom g 1 M ρ) (α : Index 2) (hα : α ≠ 0) :
    |coeff α (heatSeries ν g)| ≤ M * radiiWeight (heatRadii ν ρ) α := by
  refine abs_coeff_heatSeries_le hν hρ bound α ?_
  by_contra h
  apply hα
  ext i
  fin_cases i <;> simp <;> omega

#print axioms heatSeries_pde
#print axioms rest_heatSeries

/-! ## The quotient and its equation -/

/-- `u = −2ν · D_x φ · φ⁻¹`. -/
noncomputable def quotient (ν : ℚ) (φ : Stream 2) : Stream 2 := C (-2 * ν) * (ogfD 1 φ * φ⁻¹)

/-- The Burgers right-hand side in the OGF reading is plain ring arithmetic. -/
theorem rhs_ogf (ν : ℚ) (u : Stream 2) :
    Burgers.rhs .ogf ν u = C ν * ogfD 1 (ogfD 1 u) + C (-1) * (u * ogfD 1 u) := rfl

/-- The OGF derivative agrees with formal power-series differentiation. -/
private theorem ogfD_eq_pderiv (i : Fin 2) (a : Stream 2) :
    ogfD i a = MvPowerSeries.pderiv i a := by
  ext α
  rw [MvPowerSeries.coeff_pderiv]
  have hu : α.update i (α i + 1) = α + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  change (α i + 1 : ℚ) * a (α.update i (α i + 1)) =
    a (α + Finsupp.single i 1) * ((α i : ℚ) + 1)
  rw [hu]
  ring

/-- The quotient is Atlas's formal Cole–Hopf transform along the space axis. -/
private theorem quotient_eq_coleHopf (ν : ℚ) (φ : Stream 2) :
    quotient ν φ = MvPowerSeries.coleHopf ν 1 φ := by
  simp only [quotient, MvPowerSeries.coleHopf, ogfD_eq_pderiv]

/-- **Cole–Hopf.** If `D_t φ = ν D_x² φ` and `φ` is invertible, the quotient
solves `D_t u = −u·D_x u + ν D_x² u`. This is Atlas's formal identity
`MvPowerSeries.pderiv_coleHopf_of_heat`, read with the OGF derivative and the
stream right-hand side. -/
theorem quotient_pde (ν : ℚ) (φ : Stream 2) (hc : constantCoeff φ ≠ 0)
    (heat : ogfD 0 φ = C ν * ogfD 1 (ogfD 1 φ)) :
    ogfD 0 (quotient ν φ) = Burgers.rhs .ogf ν (quotient ν φ) := by
  have atlas := MvPowerSeries.pderiv_coleHopf_of_heat ν 0 1 φ hc
    (by simpa only [ogfD_eq_pderiv] using heat)
  rw [rhs_ogf, quotient_eq_coleHopf]
  simp only [ogfD_eq_pderiv]
  rw [atlas, map_neg, map_one]
  ring

/-- The `t = 0` slice of a stream, as a boundary input. -/
noncomputable def zeroSlice (u : Stream 2) : Stream 2 := fun α => if α 0 = 0 then u α else 0

/-- On the slice it is the stream. -/
theorem zeroSlice_apply (u : Stream 2) (α : Index 2) (zero : α 0 = 0) : zeroSlice u α = u α := by
  simp [zeroSlice, zero]

/-- The quotient is the formal Burgers stream from its own slice. -/
theorem quotient_eq_stream (ν : ℚ) (φ : Stream 2) (hc : constantCoeff φ ≠ 0)
    (heat : ogfD 0 φ = C ν * ogfD 1 (ogfD 1 φ)) :
    quotient ν φ = Burgers.stream .ogf ν (zeroSlice (quotient ν φ)) :=
  Burgers.eq_stream .ogf ν _ _ (quotient_pde ν φ hc heat) fun α zero => (zeroSlice_apply _ α zero).symm

#print axioms quotient_pde

/-! ## Exponential-sum profiles -/

/-- The profile of `D_x φ`: each `cᵢ e^(aᵢ x)` differentiates to `cᵢ aᵢ e^(aᵢ x)`. -/
def shifted (terms : List (ℚ × ℚ)) : List (ℚ × ℚ) := terms.map fun t => (t.1 * t.2, t.2)

/-- Shifting the profile is the derivative's profile. -/
theorem expSum_shifted (terms : List (ℚ × ℚ)) (j : ℕ) :
    expSum terms (j + 1) = expSum (shifted terms) j := by
  unfold expSum shifted
  induction terms with
  | nil => simp
  | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons, List.map_map] at ih ⊢
      rw [pow_succ, ih]
      ring

/-- The fit to `ρ` is unchanged by the shift. -/
theorem expSumFits_shifted (terms : List (ℚ × ℚ)) (ρ : ℚ) :
    expSumFits (shifted terms) ρ = expSumFits terms ρ := by
  unfold expSumFits shifted
  induction terms with
  | nil => rfl
  | cons head tail ih => simp [List.all_cons, ih]

/-- The constant term of the profile, `Σᵢ cᵢ`. -/
def constantTerm (terms : List (ℚ × ℚ)) : ℚ := (terms.map Prod.fst).sum

/-- The profile's value at `0`. -/
theorem expSum_zero (terms : List (ℚ × ℚ)) : expSum terms 0 = constantTerm terms := by
  unfold expSum constantTerm
  induction terms with
  | nil => rfl
  | cons head tail ih => simp

/-- The weight of the terms with `aᵢ ≠ 0`: the ones that survive at positive degree. -/
def restWeight (terms : List (ℚ × ℚ)) : ℚ :=
  (terms.map fun t => if t.2 = 0 then 0 else |t.1|).sum

/-- Non-negative. -/
theorem restWeight_nonneg (terms : List (ℚ × ℚ)) : 0 ≤ restWeight terms := by
  unfold restWeight
  induction terms with
  | nil => simp
  | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons]
      refine add_nonneg ?_ ih
      split_ifs <;> simp

/-- At positive degree only the terms with `aᵢ ≠ 0` contribute. -/
theorem profileBoundFrom_expSum (terms : List (ℚ × ℚ)) {ρ : ℚ} (hρ : 0 < ρ)
    (fits : expSumFits terms ρ = true) :
    ProfileBoundFrom (expSum terms) 1 (restWeight terms) ρ := by
  intro j hj
  unfold expSum restWeight
  induction terms with
  | nil => simp
  | cons head tail ih =>
      simp only [expSumFits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at fits
      simp only [List.map_cons, List.sum_cons, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih fits.2))
      split_ifs with h
      · rw [h, zero_pow (by omega), mul_zero, abs_zero, zero_mul]
      · exact AnalyticHeat.abs_term_le hρ fits.1 j

/-! ## The front: a Burgers stream with a certified truncation -/

/-- The heat stream of the exponential-sum profile. -/
noncomputable def expSumHeat (ν : ℚ) (terms : List (ℚ × ℚ)) : Stream 2 := heatSeries ν (expSum terms)

/-- The Burgers stream `−2ν · D_x φ · φ⁻¹`. -/
noncomputable def front (ν : ℚ) (terms : List (ℚ × ℚ)) : Stream 2 := quotient ν (expSumHeat ν terms)


/-- The heat stream's constant term is the profile's. -/
theorem constantCoeff_expSumHeat (ν : ℚ) (terms : List (ℚ × ℚ)) :
    constantCoeff (expSumHeat ν terms) = constantTerm terms := by
  rw [expSumHeat, constantCoeff_heatSeries, expSum_zero]

/-- `D_x φ` is the heat stream of the shifted profile. -/
theorem ogfD_expSumHeat (ν : ℚ) (terms : List (ℚ × ℚ)) :
    ogfD 1 (expSumHeat ν terms) = heatSeries ν (expSum (shifted terms)) := by
  rw [expSumHeat, ogfD_heatSeries]
  congr 1
  funext j
  exact expSum_shifted terms j

/-- The majorant bound of the front: `|2ν| · (Σ |cᵢ aᵢ|) / |Σ cᵢ|`. -/
noncomputable def frontBound (ν : ℚ) (terms : List (ℚ × ℚ)) : ℚ :=
  |(-2) * ν| * (expSumWeight (shifted terms) * |constantTerm terms|⁻¹)

/-- Non-negative. -/
theorem frontBound_nonneg (ν : ℚ) (terms : List (ℚ × ℚ)) : 0 ≤ frontBound ν terms :=
  mul_nonneg (abs_nonneg _)
    (mul_nonneg (AnalyticHeat.expSumWeight_nonneg _) (inv_nonneg.mpr (abs_nonneg _)))

/-- The decidable smallness condition for the inverse at radii `r`:
`(M_rest / |c|) · (∏ (1 − r_i/R_i)⁻¹ − 1) ≤ 1`. An `abbrev`, so `decide +kernel`
sees the inequality directly. -/
abbrev smallEnough (ν ρ : ℚ) (terms : List (ℚ × ℚ)) (r : Fin 2 → ℚ) : Prop :=
  restWeight terms / |constantTerm terms| * ((∏ i, (1 - r i / heatRadii ν ρ i)⁻¹) - 1) ≤ 1

/-- The front's majorant: bound `frontBound`, radii `r/2`. -/
noncomputable def frontMajorant (ν : ℚ) (terms : List (ℚ × ℚ)) (r : Fin 2 → ℚ)
    (hr : ∀ i, 0 < r i) : Majorant 2 :=
  ⟨frontBound ν terms, fun i => r i / 2, frontBound_nonneg ν terms, fun i => half_pos (hr i)⟩

/-- **The front is majorized.** Heat majorant of `D_x φ` at radii `r`, inverse
majorant of `φ⁻¹` at radii `r`, product at `r/2`, scaled by `|2ν|`. -/
theorem majorizes_front {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) (terms : List (ℚ × ℚ))
    (fits : expSumFits terms ρ = true) {r : Fin 2 → ℚ} (hr : ∀ i, 0 < r i)
    (inside : ∀ i, r i < heatRadii ν ρ i) (small : smallEnough ν ρ terms r) :
    Majorizes .ogf (front ν terms) (frontMajorant ν terms r hr) := by
  have hR := heatRadii_pos hν hρ
  -- the inverse
  have inv : Majorizes .ogf (expSumHeat ν terms)⁻¹ ⟨|constantTerm terms|⁻¹, r, _, hr⟩ :=
    majorizes_inv (expSumHeat ν terms) (constantCoeff_expSumHeat ν terms) (restWeight_nonneg terms) hR hr inside
      (rest_heatSeries hν hρ (profileBoundFrom_expSum terms hρ fits)) small
  -- the derivative, at the heat radii and then at `r`
  have der : Majorizes .ogf (ogfD 1 (expSumHeat ν terms))
      ⟨expSumWeight (shifted terms), heatRadii ν ρ, AnalyticHeat.expSumWeight_nonneg _, hR⟩ := by
    rw [ogfD_expSumHeat]
    refine majorizes_heatSeries hν hρ (AnalyticHeat.expSumWeight_nonneg _) fun j _ => ?_
    exact AnalyticHeat.profileBound_expSum (shifted terms) hρ
      (by rw [expSumFits_shifted]; exact fits) j
  have der' : Majorizes .ogf (ogfD 1 (expSumHeat ν terms))
      ⟨expSumWeight (shifted terms), r, AnalyticHeat.expSumWeight_nonneg _, hr⟩ :=
    majorizes_mono der _ le_rfl fun i => le_of_lt (inside i)
  -- the product and the scaling
  have prod := majorizes_mul r der' inv (fun _ => rfl) (fun _ => rfl)
  have scaled := majorizes_C_mul prod (-2 * ν)
  exact majorizes_mono scaled _ le_rfl fun i => le_rfl

/-- The front's constant term: `−2ν · (Σ cᵢ aᵢ) / (Σ cᵢ)`, the value of
`−2ν φ_x/φ` at the origin. The one coefficient of the opaque boundary
`zeroSlice (front ν terms)` that is read off directly. -/
theorem constantCoeff_front (ν : ℚ) (terms : List (ℚ × ℚ)) :
    constantCoeff (front ν terms) =
      -2 * ν * (constantTerm (shifted terms) * (constantTerm terms)⁻¹) := by
  simp only [front, quotient, map_mul, constantCoeff_C, ogfD_expSumHeat, constantCoeff_heatSeries,
    expSum_zero, constantCoeff_inv, constantCoeff_expSumHeat]

/-- The front's tail certificate, named so that `hasSum` and `truncationBound`
are available separately. -/
noncomputable def certificate {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) (terms : List (ℚ × ℚ))
    (fits : expSumFits terms ρ = true) {r : Fin 2 → ℚ} (hr : ∀ i, 0 < r i)
    (inside : ∀ i, r i < heatRadii ν ρ i) (small : smallEnough ν ρ terms r) (box : Box 2)
    (boxInside : ∀ i, box.radius i < r i / 2) : TailCertificate .ogf (front ν terms) :=
  ⟨frontMajorant ν terms r hr, box, boxInside, majorizes_front hν hρ terms fits hr inside small⟩

/-! ## The analytic field of the heat stream and of the front -/

/-- The classical field of the heat stream of the exponential sum:
`Σᵢ cᵢ e^(ν aᵢ² t + aᵢ x)` at `(t, x)`. -/
noncomputable def expSumField (ν : ℚ) (terms : List (ℚ × ℚ)) (x : Fin 2 → ℝ) : ℝ :=
  (terms.map fun t => (t.1 : ℝ) * Real.exp (ν * t.2 ^ 2 * x 0 + t.2 * x 1)).sum

/-- The heat stream of the profile `a^j` is Atlas's bivariate exponential
series with rates `ν a²` in time and `a` in space. -/
private theorem heatSeries_pow_eq (ν a : ℚ) :
    heatSeries ν (fun j => a ^ j) =
      MvPowerSeries.ColeHopf.exponentialSeries₂ (ν * a ^ 2) a := by
  ext α
  rw [coeff_heatSeries, MvPowerSeries.ColeHopf.coeff_exponentialSeries₂, factorial_two]
  ring

/-- One exponential: the heat stream of the profile `a^j` sums to
`e^(ν a² t + a x)` at every real point. The convergence is Atlas's
`hasSum_exponentialSeries₂`. -/
theorem hasSum_heatSeries_pow (ν a : ℚ) (x : Fin 2 → ℝ) :
    HasSum (seriesTerm .ogf (heatSeries ν fun j => a ^ j) x)
      (Real.exp (ν * a ^ 2 * x 0 + a * x 1)) := by
  have atlas := MvPowerSeries.ColeHopf.hasSum_exponentialSeries₂ (ν * a ^ 2) a x
  rw [← heatSeries_pow_eq] at atlas
  push_cast at atlas
  exact atlas.congr_fun fun α => seriesTerm_ogf _ x α

/-- The heat stream is linear in the profile: one more exponential term. -/
theorem heatSeries_expSum_cons (ν : ℚ) (t : ℚ × ℚ) (ts : List (ℚ × ℚ)) :
    heatSeries ν (expSum (t :: ts)) =
      C t.1 * heatSeries ν (fun j => t.2 ^ j) + heatSeries ν (expSum ts) := by
  ext α
  rw [map_add, coeff_C_mul, coeff_heatSeries, coeff_heatSeries, coeff_heatSeries]
  simp only [expSum, List.map_cons, List.sum_cons]
  ring

theorem heatSeries_expSum_nil (ν : ℚ) : heatSeries ν (expSum []) = 0 := by
  ext α
  simp [coeff_heatSeries, expSum]

/-- **The heat stream of an exponential sum sums to its classical field** at
every real point: no box is needed, the field is entire. -/
theorem hasSum_heatSeries_expSum (ν : ℚ) (terms : List (ℚ × ℚ)) (x : Fin 2 → ℝ) :
    HasSum (seriesTerm .ogf (heatSeries ν (expSum terms)) x) (expSumField ν terms x) := by
  induction terms with
  | nil =>
      rw [heatSeries_expSum_nil]
      simp only [expSumField, List.map_nil, List.sum_nil]
      refine hasSum_zero.congr_fun fun α => ?_
      rw [seriesTerm_ogf, map_zero]
      simp
  | cons t ts ih =>
      rw [heatSeries_expSum_cons]
      have h := ((hasSum_heatSeries_pow ν t.2 x).mul_left (t.1 : ℝ)).add ih
      simp only [expSumField, List.map_cons, List.sum_cons] at h ⊢
      refine h.congr_fun fun α => ?_
      rw [seriesTerm_ogf, seriesTerm_ogf, seriesTerm_ogf, map_add, coeff_C_mul]
      push_cast
      ring

theorem analyticField_heatSeries_expSum (ν : ℚ) (terms : List (ℚ × ℚ)) (x : Fin 2 → ℝ) :
    analyticField .ogf (heatSeries ν (expSum terms)) x = expSumField ν terms x :=
  (hasSum_heatSeries_expSum ν terms x).tsum_eq

/-- **The front's analytic field is the Cole–Hopf quotient of classical
fields**, `−2ν (Σ cᵢ aᵢ e^(ν aᵢ² t + aᵢ x)) / (Σ cᵢ e^(ν aᵢ² t + aᵢ x))`, on a box
strictly inside the radii `r/2` of its majorant; the denominator does not
vanish there. The premises are those of `front_truncation`. -/
theorem analyticField_front {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ) (terms : List (ℚ × ℚ))
    (c0 : constantTerm terms ≠ 0) (fits : expSumFits terms ρ = true) {r : Fin 2 → ℚ}
    (hr : ∀ i, 0 < r i) (inside : ∀ i, r i < heatRadii ν ρ i) (small : smallEnough ν ρ terms r)
    (box : Box 2) (boxInside : ∀ i, box.radius i < r i / 2) {x : Fin 2 → ℝ} (hx : box.Mem x) :
    expSumField ν terms x ≠ 0 ∧
      analyticField .ogf (front ν terms) x =
        -2 * ν * expSumField ν (shifted terms) x / expSumField ν terms x := by
  have hR := heatRadii_pos hν hρ
  have hc : constantCoeff (expSumHeat ν terms) ≠ 0 := by rw [constantCoeff_expSumHeat]; exact c0
  have inv : Majorizes .ogf (expSumHeat ν terms)⁻¹ ⟨|constantTerm terms|⁻¹, r, _, hr⟩ :=
    majorizes_inv (expSumHeat ν terms) (constantCoeff_expSumHeat ν terms) (restWeight_nonneg terms)
      hR hr inside (rest_heatSeries hν hρ (profileBoundFrom_expSum terms hρ fits)) small
  have phi : Majorizes .ogf (expSumHeat ν terms)
      ⟨expSumWeight terms, heatRadii ν ρ, AnalyticHeat.expSumWeight_nonneg _, hR⟩ :=
    majorizes_heatSeries hν hρ (AnalyticHeat.expSumWeight_nonneg _) fun j _ =>
      AnalyticHeat.profileBound_expSum terms hρ fits j
  have der : Majorizes .ogf (ogfD 1 (expSumHeat ν terms))
      ⟨expSumWeight (shifted terms), heatRadii ν ρ, AnalyticHeat.expSumWeight_nonneg _, hR⟩ := by
    rw [ogfD_expSumHeat]
    refine majorizes_heatSeries hν hρ (AnalyticHeat.expSumWeight_nonneg _) fun j _ => ?_
    exact AnalyticHeat.profileBound_expSum (shifted terms) hρ
      (by rw [expSumFits_shifted]; exact fits) j
  have insideR : ∀ i, box.radius i < r i := fun i =>
    lt_of_lt_of_le (boxInside i) (half_le_self (hr i).le)
  have insideH : ∀ i, box.radius i < heatRadii ν ρ i := fun i => (insideR i).trans (inside i)
  obtain ⟨finv, fne⟩ := analyticField_inv hc phi inv insideH insideR hx
  have fφ : analyticField .ogf (expSumHeat ν terms) x = expSumField ν terms x :=
    analyticField_heatSeries_expSum ν terms x
  have fD : analyticField .ogf (ogfD 1 (expSumHeat ν terms)) x = expSumField ν (shifted terms) x := by
    rw [ogfD_expSumHeat]
    exact analyticField_heatSeries_expSum ν (shifted terms) x
  refine ⟨fφ ▸ fne, ?_⟩
  simp only [front, quotient]
  rw [analyticField_C_mul, analyticField_mul der inv insideH insideR hx, finv, fD, fφ,
    div_eq_mul_inv]
  push_cast
  ring

/-! ## Windows: the front's coefficients from a checked inverse table

A field bound on the front needs its window coefficients as rationals the
kernel can compute. `φ` and `D_x φ` have closed-form coefficients; the window
of `φ⁻¹` is a table `Q` computed outside Lean and *checked* here by the
finite identity `(φ · Q)_k = [k = 0]` on the grid (`coeff_inv_window`). The
front's window is then `−2ν · (D_x φ · Q)` on the grid, and
`abs_windowField_sub_le` bounds the window field by a rational sum. -/

open Lowering in
theorem coeff_toIndex_expSumHeat (ν : ℚ) (terms : List (ℚ × ℚ)) (k : Degrees 2) :
    coeff k.toIndex (expSumHeat ν terms) = heatCoeff ν terms k := by
  rw [expSumHeat, coeff_heatSeries, factorial_two]
  simp only [GimleLean.Streams.ColeHopfWindow.heatCoeff,
    GimleLean.Streams.ColeHopfWindow.expSum, AnalyticHeat.expSum,
    Degrees.toIndex_apply]

/-- The heat stream of an exponential sum is Atlas's finite exponential heat series. -/
theorem expSumHeat_eq_atlasHeat (ν : ℚ) (terms : List (ℚ × ℚ)) :
    expSumHeat ν terms = GimleLean.Streams.ColeHopfWindow.atlasHeat ν terms := by
  ext α
  have old := coeff_toIndex_expSumHeat ν terms (⇑α)
  have new := GimleLean.Streams.ColeHopfWindow.coeff_atlasHeat ν terms (⇑α)
  simp only [toIndex_coe] at old new
  exact old.trans new.symm

/-- The product front is Atlas's Cole–Hopf transform of the same heat series. -/
theorem front_eq_atlasFront (ν : ℚ) (terms : List (ℚ × ℚ)) :
    front ν terms = GimleLean.Streams.ColeHopfWindow.atlasFront ν terms := by
  rw [front, quotient_eq_coleHopf, expSumHeat_eq_atlasHeat]
  rfl

open Lowering in
/-- The checked inverse table is the window of the inverse heat stream. -/
theorem coeff_inv_expSumHeat_window {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : constantTerm terms ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) :
    ∀ k ∈ grid 2 (fun i => N i - 1),
      coeff k.toIndex (expSumHeat ν terms)⁻¹ = Q k := by
  rw [expSumHeat_eq_atlasHeat]
  exact GimleLean.Streams.ColeHopfWindow.coeff_inv_atlasHeat_window
    (by simpa [GimleLean.Streams.ColeHopfWindow.expSum, constantTerm] using c0) hN identity

open Lowering in
theorem coeff_toIndex_front {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : constantTerm terms ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) :
    ∀ k ∈ grid 2 (fun i => N i - 1),
      coeff k.toIndex (front ν terms) = frontWindow ν terms Q k := by
  rw [front_eq_atlasFront]
  exact GimleLean.Streams.ColeHopfWindow.coeff_atlasFront_window
    (by simpa [GimleLean.Streams.ColeHopfWindow.expSum, constantTerm] using c0) hN identity

open Lowering in
theorem windowSpread_eq {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : constantTerm terms ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) (b : Box 2) :
    (∑ α ∈ window N, (if α = 0 then (0 : ℝ) else
      |((coeff α (front ν terms) : ℚ) : ℝ)| * ∏ i, ((b.radius i : ℚ) : ℝ) ^ α i)) =
      ((windowSpread ν terms Q b N : ℚ) : ℝ) := by
  rw [front_eq_atlasFront]
  exact GimleLean.Streams.ColeHopfWindow.windowSpread_eq
    (by simpa [GimleLean.Streams.ColeHopfWindow.expSum, constantTerm] using c0) hN identity b

open Lowering in
theorem frontValue_eq {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : constantTerm terms ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q)
    (p : Fin 2 → ℚ) :
    windowField .ogf N (front ν terms) (fun i => (p i : ℝ)) =
      ((frontValue ν terms Q N p : ℚ) : ℝ) := by
  rw [front_eq_atlasFront]
  exact GimleLean.Streams.ColeHopfWindow.frontValue_eq
    (by simpa [GimleLean.Streams.ColeHopfWindow.expSum, constantTerm] using c0) hN identity p

open Lowering in
theorem frontWindow_zero_eq {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : constantTerm terms ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) :
    coeff 0 (front ν terms) = frontWindow ν terms Q 0 := by
  rw [front_eq_atlasFront]
  exact GimleLean.Streams.ColeHopfWindow.frontWindow_zero_eq
    (by simpa [GimleLean.Streams.ColeHopfWindow.expSum, constantTerm] using c0) hN identity

#print axioms majorizes_front
#print axioms analyticField_front
end GimleLean.Streams.ColeHopf
