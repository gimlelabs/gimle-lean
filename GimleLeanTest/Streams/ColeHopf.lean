module

public import GimleLean.Streams.ColeHopf

/-! Regressions for the majorant calculus and the Cole–Hopf front.

The front of `φ(0, x) = 1 + e^(−x)` at `ν = 1/2` is `u = 1/(1 + e^(x − t/2))`.
Pinned here: the heat stream and the front are Atlas's exponential heat series
and its Cole–Hopf transform; the quotient solves the formal Burgers equation
and is the formal Burgers stream of its own slice; the ordinary derivative is
a derivation that commutes across axes; the inverse's majorant condition is
exactly what limits the radii (`r = (2/3, 1/2)` is tight, and `(1, 1/2)`
fails); a profile that does not fit `ρ` is refused; a box on the halved radii
is refused; the certified error of the front and its majorant bound; the
front's value at the origin; a zero constant term makes `smallEnough`
trivially true, which is why the constant term is a separate hypothesis; the
analytic field of the front on the box is the classical front and the band
`[2/5, 3/5]` holds there while a tighter bound fails at a corner; and the
front's low coefficients follow from a checked inverse table, which a wrong
table fails. The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Streams.ColeHopf

open GimleLean.Streams GimleLean.Streams.ColeHopf
open GimleLean.Streams.ColeHopfWindow (WindowIdentity frontWindow windowSpread frontValue)
open GimleLean.Streams.Lowering
open GimleLean.Streams.AnalyticHeat (expSumFits)
open MvPowerSeries (constantCoeff)

/-! ### Atlas bridge -/

example (viscosity : ℚ) (profile : List (ℚ × ℚ)) :
    expSumHeat viscosity profile =
      GimleLean.Streams.ColeHopfWindow.atlasHeat viscosity profile :=
  expSumHeat_eq_atlasHeat viscosity profile

example (viscosity : ℚ) (profile : List (ℚ × ℚ)) :
    front viscosity profile =
      GimleLean.Streams.ColeHopfWindow.atlasFront viscosity profile :=
  front_eq_atlasFront viscosity profile

/-! ### The derivative as a derivation -/

example {d : Nat} (i : Fin d) (a b : Stream d) : ogfD i (a * b) = ogfD i a * b + a * ogfD i b :=
  ogfD_mul i a b

example {d : Nat} (i j : Fin d) (a : Stream d) : ogfD i (ogfD j a) = ogfD j (ogfD i a) :=
  ogfD_comm i j a

/-! ### The front of `1 + e^(−x)` -/

/-- `1 + e^(−x)` as `[(c, a)]` pairs. -/
def terms : List (ℚ × ℚ) := [(1, 0), (1, -1)]

/-- The viscosity. -/
def ν : ℚ := 1 / 2

/-- The profile radius. -/
def ρ : ℚ := 1

/-- The radii for the inverse. -/
def r : Fin 2 → ℚ := ![2 / 3, 1 / 2]

/-- The box `|t| ≤ 1/6`, `|x| ≤ 1/8`. -/
def box : Box 2 := ⟨![1 / 6, 1 / 8], fun i => by fin_cases i <;> norm_num⟩

/-- The window `16 × 16`. -/
def N : Fin 2 → ℕ := ![16, 16]

theorem hν : 0 < ν := by norm_num [ν]
theorem hρ : 0 < ρ := by norm_num [ρ]
theorem c0 : constantTerm terms ≠ 0 := by decide +kernel
theorem fits : expSumFits terms ρ = true := by decide +kernel
theorem hr : ∀ i, 0 < r i := by decide +kernel
theorem inside : ∀ i, r i < heatRadii ν ρ i := by decide +kernel
theorem small : smallEnough ν ρ terms r := by decide +kernel
theorem boxInside : ∀ i, box.radius i < r i / 2 := by decide +kernel

/-- The heat stream of the profile solves the viscous heat equation, so the
front solves the formal Burgers equation. -/
theorem front_pde : ogfD 0 (front ν terms) = Burgers.rhs .ogf ν (front ν terms) :=
  quotient_pde ν (expSumHeat ν terms)
    (by rw [constantCoeff_expSumHeat]; exact c0) (heatSeries_pde ν _)

/-- The front is the formal Burgers stream of its own `t = 0` slice. -/
theorem front_eq_stream :
    front ν terms = Burgers.stream .ogf ν (zeroSlice (front ν terms)) :=
  quotient_eq_stream ν (expSumHeat ν terms)
    (by rw [constantCoeff_expSumHeat]; exact c0) (heatSeries_pde ν _)

/-- The front's value at the origin is `1/2`: `u(0, 0) = 1/(1 + e⁰)`. -/
theorem constantCoeff_front_eq : constantCoeff (front ν terms) = 1 / 2 := by
  rw [constantCoeff_front]
  decide +kernel

/-- The front's majorant bound is `1/2`, at radii `(1/3, 1/4)`. -/
theorem frontBound_eq : frontBound ν terms = 1 / 2 := by decide +kernel

/-- The certified truncation error at window `16 × 16`. -/
theorem error_eq : tailBound (frontMajorant ν terms r hr) box N = 1 / 16384 := by decide +kernel

/-- **The certified truncation.** The front differs from its `16 × 16` window
by at most `1/16384` everywhere on the box. -/
theorem bound : TruncationBound .ogf (front ν terms) box N (1 / 16384) :=
  ((certificate hν hρ terms fits hr inside small box boxInside).truncationBound N).mono
    (le_of_eq error_eq)

/-! ### The side conditions, and what fails -/

/-- The inverse's condition is tight at `r = (2/3, 1/2)`: with `r = (1, 1/2)` the
ratio tail is `(1/2)·(4 − 1) = 3/2 > 1`. -/
example : ¬ smallEnough ν ρ terms ![1, 1 / 2] := by
  unfold smallEnough; decide +kernel

/-- `1 + e^(−x)` does not fit `ρ = 2` (`|−1| · 2 > 1`). -/
example : expSumFits terms 2 = false := by decide +kernel

/-- A box reaching the halved radius `1/3` in `t` is rejected. -/
example : ¬ ∀ i,
    (⟨![1 / 3, 1 / 8], fun i => by fin_cases i <;> norm_num⟩ : Box 2).radius i < r i / 2 := by
  decide +kernel

/-- A box strictly between the halved and the unhalved radii is rejected: the
product really costs a factor two. -/
example : ¬ ∀ i,
    (⟨![1 / 2, 1 / 8], fun i => by fin_cases i <;> norm_num⟩ : Box 2).radius i < r i / 2 := by
  decide +kernel

/-- A profile with zero constant term has no inverse to speak of: `smallEnough`
is then trivially true (`x / 0 = 0`), so the constant term is a separate
hypothesis wherever the inverse is used. -/
example : constantTerm [((1 : ℚ), (1 : ℚ)), (-1, 0)] = 0 := by decide +kernel
example : smallEnough ν ρ [((1 : ℚ), (1 : ℚ)), (-1, 0)] ![1, 1] := by decide +kernel

/-- An `ε` below the certified bound is not reached by this route. -/
example : ¬ tailBound (frontMajorant ν terms r hr) box N ≤ 1 / 20000 := by decide +kernel

/-- A finer window certifies a smaller error. -/
example : tailBound (frontMajorant ν terms r hr) box ![20, 20] = 1 / 262144 := by decide +kernel

/-! ### The analytic field -/

/-- The field of the unit stream and of a scaled stream. -/
example (x : Fin 2 → ℝ) : analyticField .ogf (1 : Stream 2) x = 1 := analyticField_one x

example (q : ℚ) (a : Stream 2) (x : Fin 2 → ℝ) :
    analyticField .ogf (MvPowerSeries.C q * a) x = q * analyticField .ogf a x :=
  analyticField_C_mul q a x

/-- The heat stream of `1 + e^(−x)` at `ν = 1/2` sums to `1 + e^(t/2 − x)` everywhere. -/
example (x : Fin 2 → ℝ) :
    analyticField .ogf (expSumHeat ν terms) x = expSumField ν terms x :=
  analyticField_heatSeries_expSum ν terms x

/-- On the certified box the front's analytic field is `1/(1 + e^(x − t/2))`:
the Cole–Hopf quotient of the classical heat fields, `−2ν · (−e^(t/2 − x)) /
(1 + e^(t/2 − x))` at `ν = 1/2`. -/
theorem front_field_eq {x : Fin 2 → ℝ} (hx : box.Mem x) :
    analyticField .ogf (front ν terms) x = 1 / (1 + Real.exp (x 1 - x 0 / 2)) := by
  obtain ⟨_, eq⟩ := analyticField_front hν hρ terms c0 fits hr inside small box boxInside hx
  rw [eq]
  have shift : Real.exp (x 1 - x 0 / 2) = (Real.exp (x 0 / 2 - x 1))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have num : expSumField ν (shifted terms) x = -Real.exp (x 0 / 2 - x 1) := by
    simp only [expSumField, shifted, terms, ν, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    ring_nf
  have den : expSumField ν terms x = 1 + Real.exp (x 0 / 2 - x 1) := by
    simp only [expSumField, terms, ν, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring_nf
    rw [Real.exp_zero]
  rw [num, den, shift]
  have pos := Real.exp_pos (x 0 / 2 - x 1)
  simp only [ν]
  push_cast
  field_simp
  ring

/-- The box is `|x − t/2| ≤ 5/24`. -/
private theorem shift_bound {x : Fin 2 → ℝ} (hx : box.Mem x) : |x 1 - x 0 / 2| ≤ 5 / 24 := by
  have h0 := hx 0
  have h1 := hx 1
  simp only [box, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  push_cast at h0 h1
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- **The band.** On the box, `2/5 ≤ u ≤ 3/5`, from `s + 1 ≤ e^s` alone:
`e^s ≥ 19/24` and `e^(−s) ≥ 19/24` for `|s| ≤ 5/24`. -/
theorem front_band {x : Fin 2 → ℝ} (hx : box.Mem x) :
    2 / 5 ≤ analyticField .ogf (front ν terms) x ∧ analyticField .ogf (front ν terms) x ≤ 3 / 5 := by
  rw [front_field_eq hx]
  have hs := shift_bound hx
  rw [abs_le] at hs
  set s := x 1 - x 0 / 2 with hs_def
  have up := Real.add_one_le_exp s
  have low := Real.add_one_le_exp (-s)
  rw [Real.exp_neg] at low
  have pos := Real.exp_pos s
  have cancel : Real.exp s * (Real.exp s)⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
  have inv_pos : 0 < (Real.exp s)⁻¹ := inv_pos.mpr pos
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left low pos.le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The corner `(t, x) = (1/6, −1/8)` lies in the box. -/
theorem corner_mem : box.Mem ![1 / 6, -1 / 8] := by
  intro i
  fin_cases i <;> norm_num [box]

/-- At the corner the front exceeds `27/50`: `u = 1/(1 + e^(−5/24))` and
`e^(−5/24) ≤ 24/29`. The band's two numbers are not sharp. -/
theorem front_corner_gt : 27 / 50 < analyticField .ogf (front ν terms) ![1 / 6, -1 / 8] := by
  rw [front_field_eq corner_mem]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have arg : (-1 / 8 : ℝ) - 1 / 6 / 2 = -(5 / 24) := by norm_num
  rw [arg, Real.exp_neg]
  have low := Real.add_one_le_exp (5 / 24 : ℝ)
  have pos := Real.exp_pos (5 / 24 : ℝ)
  rw [lt_div_iff₀ (by positivity)]
  have : (Real.exp (5 / 24))⁻¹ ≤ 24 / 29 := by
    rw [inv_le_comm₀ pos (by norm_num)]
    linarith
  linarith

/-- A point just outside the box is not covered by the identification. -/
example : ¬ box.Mem ![1 / 6, 1 / 4] := by
  intro h
  have := h 1
  norm_num [box] at this

/-! ### The window route

A `2 × 2` inverse table for `φ = 1 + e^(t/2 − x)`, checked by the kernel, gives
the front's low coefficients: `u(0,0) = 1/2` and `∂_x u(0,0) = −1/4`. -/

/-- The window of `φ⁻¹` below `2 × 2`. -/
def Q (k : Degrees 2) : ℚ :=
  if k = ![0, 0] then 1 / 2 else if k = ![0, 1] then 1 / 4 else if k = ![1, 0] then -1 / 8 else 0

theorem windowIdentity : WindowIdentity ν terms ![2, 2] Q := by decide +kernel

theorem positiveWindow : ∀ i, 0 < (![2, 2] : Fin 2 → ℕ) i := by decide +kernel

/-- A table with one wrong entry is refused by the identity. -/
example : ¬ WindowIdentity ν terms ![2, 2] (fun k => if k = 0 then 1 / 3 else Q k) := by
  decide +kernel

/-- The front's constant coefficient, from the table. -/
theorem front_coeff_zero : MvPowerSeries.coeff 0 (front ν terms) = 1 / 2 := by
  rw [frontWindow_zero_eq c0 positiveWindow windowIdentity]
  decide +kernel

/-- The front's `x`-coefficient is `−1/4`, the slope of `1/(1 + e^x)` at `0`. -/
theorem front_coeff_x :
    MvPowerSeries.coeff (Degrees.toIndex ![0, 1]) (front ν terms) = -1 / 4 := by
  rw [coeff_toIndex_front c0 positiveWindow windowIdentity ![0, 1] (by decide +kernel)]
  decide +kernel

/-- The table is the window of the inverse heat stream. -/
example : MvPowerSeries.coeff (Degrees.toIndex ![1, 0]) (expSumHeat ν terms)⁻¹ = -1 / 8 := by
  rw [coeff_inv_expSumHeat_window c0 positiveWindow windowIdentity ![1, 0] (by decide +kernel)]
  decide +kernel

/-- The window field at a rational point and the window's spread are the
rational sums the kernel computes. -/
example (p : Fin 2 → ℚ) :
    windowField .ogf ![2, 2] (front ν terms) (fun i => (p i : ℝ)) =
      ((frontValue ν terms Q ![2, 2] p : ℚ) : ℝ) :=
  frontValue_eq c0 positiveWindow windowIdentity p

example : frontValue ν terms Q ![2, 2] ![0, 1] = 1 / 4 := by decide +kernel

example : windowSpread ν terms Q box ![2, 2] = 5 / 96 := by decide +kernel

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Streams.ogfD_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ogfD_mul
/--
info: 'GimleLean.Streams.ogfD_comm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ogfD_comm
/--
info: 'GimleLean.Streams.ogfD_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ogfD_inv
/--
info: 'GimleLean.Streams.majorizes_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.majorizes_mono
/--
info: 'GimleLean.Streams.majorizes_C_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.majorizes_C_mul
/--
info: 'GimleLean.Streams.majorizes_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.majorizes_mul
/--
info: 'GimleLean.Streams.majorizes_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.majorizes_inv
/--
info: 'GimleLean.Streams.analyticField_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.analyticField_mul
/--
info: 'GimleLean.Streams.analyticField_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.analyticField_inv
/--
info: 'GimleLean.Streams.coeff_inv_window'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.coeff_inv_window
/--
info: 'GimleLean.Streams.abs_windowField_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.abs_windowField_sub_le
/--
info: 'GimleLean.Streams.ColeHopf.heatSeries_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.heatSeries_pde
/--
info: 'GimleLean.Streams.ColeHopf.ogfD_heatSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.ogfD_heatSeries
/--
info: 'GimleLean.Streams.ColeHopf.constantCoeff_heatSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.constantCoeff_heatSeries
/--
info: 'GimleLean.Streams.ColeHopf.radiiWeight_heatRadii'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.radiiWeight_heatRadii
/--
info: 'GimleLean.Streams.ColeHopf.majorizes_heatSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.majorizes_heatSeries
/--
info: 'GimleLean.Streams.ColeHopf.rest_heatSeries'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.rest_heatSeries
/--
info: 'GimleLean.Streams.ColeHopf.quotient_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.quotient_pde
/--
info: 'GimleLean.Streams.ColeHopf.quotient_eq_stream'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.quotient_eq_stream
/--
info: 'GimleLean.Streams.ColeHopf.expSum_shifted'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.expSum_shifted
/--
info: 'GimleLean.Streams.ColeHopf.profileBoundFrom_expSum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.profileBoundFrom_expSum
/--
info: 'GimleLean.Streams.ColeHopf.majorizes_front'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.majorizes_front
/--
info: 'GimleLean.Streams.ColeHopf.constantCoeff_front'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.constantCoeff_front
/--
info: 'GimleLean.Streams.ColeHopf.hasSum_heatSeries_pow'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.hasSum_heatSeries_pow
/--
info: 'GimleLean.Streams.ColeHopf.hasSum_heatSeries_expSum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.hasSum_heatSeries_expSum
/--
info: 'GimleLean.Streams.ColeHopf.analyticField_heatSeries_expSum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.analyticField_heatSeries_expSum
/--
info: 'GimleLean.Streams.ColeHopf.analyticField_front'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.analyticField_front
/--
info: 'GimleLean.Streams.ColeHopf.expSumHeat_eq_atlasHeat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.expSumHeat_eq_atlasHeat
/--
info: 'GimleLean.Streams.ColeHopf.front_eq_atlasFront'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.front_eq_atlasFront
/--
info: 'GimleLean.Streams.ColeHopf.coeff_inv_expSumHeat_window'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.coeff_inv_expSumHeat_window
/--
info: 'GimleLean.Streams.ColeHopf.coeff_toIndex_front'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.coeff_toIndex_front
/--
info: 'GimleLean.Streams.ColeHopf.windowSpread_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.windowSpread_eq
/--
info: 'GimleLean.Streams.ColeHopf.frontValue_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.frontValue_eq
/--
info: 'GimleLean.Streams.ColeHopf.frontWindow_zero_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopf.frontWindow_zero_eq
/--
info: 'GimleLeanTest.Streams.ColeHopf.front_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.front_pde
/--
info: 'GimleLeanTest.Streams.ColeHopf.front_eq_stream'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.front_eq_stream
/--
info: 'GimleLeanTest.Streams.ColeHopf.constantCoeff_front_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.constantCoeff_front_eq
/--
info: 'GimleLeanTest.Streams.ColeHopf.error_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.error_eq
/--
info: 'GimleLeanTest.Streams.ColeHopf.bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.bound
/--
info: 'GimleLeanTest.Streams.ColeHopf.front_field_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.front_field_eq
/--
info: 'GimleLeanTest.Streams.ColeHopf.front_band'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.front_band
/--
info: 'GimleLeanTest.Streams.ColeHopf.front_corner_gt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.front_corner_gt
/--
info: 'GimleLeanTest.Streams.ColeHopf.windowIdentity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.windowIdentity
/--
info: 'GimleLeanTest.Streams.ColeHopf.front_coeff_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.front_coeff_zero
/--
info: 'GimleLeanTest.Streams.ColeHopf.front_coeff_x'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.ColeHopf.front_coeff_x

end GimleLeanTest.Streams.ColeHopf
