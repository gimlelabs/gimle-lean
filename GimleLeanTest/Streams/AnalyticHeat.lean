module

public import GimleLean.Streams.AnalyticHeat
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Regressions for heat streams of analytic profiles.

Pinned here: the profile round-trips through either basis; a polynomial profile
reproduces the polynomial heat stream; the profile `e^x` has the certified
truncation error `1/12288` on a box and its analytic field is `exp (x + t)`; a
profile violating its claimed bound has no profile bound, and a profile with a
finite radius of convergence has a divergent heat series inside every would-be
box, so no certificate of any majorant covers that point; boxes on or beyond
the radii `[ρ², ρ]` are rejected; exponential sums and their decided fit. The
last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Streams.AnalyticHeat

open GimleLean.Streams
open GimleLean.Streams.AnalyticHeat

/-! ### The profile `e^x` -/

/-- Raw EGF coefficients of `e^x`: every derivative at `0` is `1`. -/
def g : ℕ → ℚ := fun _ => 1

/-- Every raw EGF coefficient of the heat stream is `1`: the EGF of `e^(x+t)`. -/
theorem stream_egf (α : Index 2) : stream .egf g α = 1 := stream_egf_apply g α

/-- The certified profile bound, for **every** `j`: `|1| ≤ 1 · 1^(−j)`. -/
theorem profileBound : ProfileBound g 1 1 := by
  intro j
  simp [g]

/-- The heat majorant `M = 1`, radii `[1², 1]`. -/
def majorant : Majorant 2 := heatMajorant 1 1 (by norm_num) (by norm_num)

/-- `|t| ≤ 1/4`, `|x| ≤ 1/2`. -/
def box : Box 2 := ⟨![1 / 4, 1 / 2], fun i => by fin_cases i <;> norm_num⟩

/-- The window `t`-degree `< 8`, `x`-degree `< 16`. -/
def window : Fin 2 → ℕ := ![8, 16]

/-- The box is strictly inside the radii, checked by the kernel. -/
theorem inside : ∀ i, box.radius i < majorant.radius i := by
  decide +kernel

/-- `ε = 1 · (4^(−8) + 2^(−16)) · (4/3) · 2 = 1/12288`, computed exactly by the kernel. -/
theorem error_eq : tailBound majorant box window = 1 / 12288 := by
  decide +kernel

/-- **Certified bound**: uniformly on the box, `|F − W| ≤ 1/12288`. -/
theorem bound (basis : Basis) : TruncationBound basis (stream basis g) box window (1 / 12288) :=
  error_eq ▸ truncationBound basis (by norm_num) (by norm_num) profileBound box inside window

/-- The certificate's error is the tail bound of the heat majorant. -/
example (basis : Basis) :
    (certificate basis (by norm_num) (by norm_num) profileBound box inside).error window =
      1 / 12288 :=
  (certificate_error basis _ _ profileBound box inside window).trans error_eq

private theorem seriesTerm_eq (basis : Basis) (y : Fin 2 → ℝ) (α : Index 2) :
    seriesTerm basis (stream basis g) y α =
      ∏ i, y i ^ α i / ((α i).factorial : ℝ) := by
  rw [seriesTerm, decode_stream, Fin.prod_univ_two, Fin.prod_univ_two]
  change ((1 / factorial α : ℚ) : ℝ) * _ = _
  simp only [factorial, Fin.prod_univ_two]
  push_cast
  field_simp

private theorem hasSum_exp (r : ℝ) : HasSum (fun k => r ^ k / (k.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

/-- At every real point `(t, x)` the heat series converges to `exp (x + t)`. -/
theorem hasSum_field (basis : Basis) (y : Fin 2 → ℝ) :
    HasSum (seriesTerm basis (stream basis g) y) (Real.exp (y 1 + y 0)) := by
  have h := hasSum_index_prod (fun i k => y i ^ k / (k.factorial : ℝ)) (fun i => Real.exp (y i))
    (fun i => by
      simpa [norm_div, norm_pow, Real.norm_eq_abs] using Real.summable_pow_div_factorial |y i|)
    (fun i => hasSum_exp (y i))
  rw [Fin.prod_univ_two, ← Real.exp_add, add_comm] at h
  exact (funext (seriesTerm_eq basis y)) ▸ h

/-- **The analytic field is `exp (x + t)`**, everywhere, hence on the box. -/
theorem analyticField_eq (basis : Basis) (y : Fin 2 → ℝ) :
    analyticField basis (stream basis g) y = Real.exp (y 1 + y 0) :=
  (hasSum_field basis y).tsum_eq

/-- On `|t| ≤ 1/4`, `|x| ≤ 1/2`, the window field at `(8, 16)` is within
`1/12288` of `exp (x + t)`. -/
theorem exp_bound (basis : Basis) (y : Fin 2 → ℝ) (hy : box.Mem y) :
    |Real.exp (y 1 + y 0) - windowField basis window (stream basis g) y| ≤ 1 / 12288 := by
  have h := bound basis y hy
  rw [analyticField_eq] at h
  push_cast at h
  exact h

/-- The analytic field and the window field do not depend on the basis. -/
example (basis : Basis) (N : Fin 2 → ℕ) :
    analyticField basis (stream basis g) = analyticField .ogf (series g) ∧
      windowField basis N (stream basis g) = windowField .ogf N (series g) :=
  ⟨analyticField_stream basis g, windowField_stream basis g N⟩

/-! ### Representation -/

/-- The profile is recovered from its stream in either basis, and conversely. -/
example (basis : Basis) (h : ℕ → ℚ) (p : Stream 1) :
    coeffs basis (profile basis h) = h ∧ profile basis (coeffs basis p) = p :=
  ⟨coeffs_profile basis h, profile_coeffs basis p⟩

/-- `e^x` as a one-axis EGF stream is all ones; as an OGF stream it is `1/j!`. -/
example (α : Index 1) : profile .egf g α = 1 := profile_egf_apply _ α

example (α : Index 1) : profile .ogf g α = 1 / ((α 0).factorial : ℚ) := profile_ogf_apply _ α

/-- The OGF heat coefficient at `(n, k) = (1, 2)` of `e^x` is `1/(1!·2!)`. -/
example : stream .ogf g (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 / 2 := by
  rw [stream_ogf_apply]
  simp [g]

/-- The boundary carries the profile on `t = 0` and nothing at positive `t`-degree. -/
example (h : ℕ → ℚ) : boundary .egf h (Finsupp.single 0 1) = 0 := by
  rw [boundary_egf_apply]
  simp

/-- The stream satisfies the formal heat equation and carries the boundary. -/
example (basis : Basis) (h : ℕ → ℚ) :
    derivative basis 0 (stream basis h) =
        derivative basis 1 (derivative basis 1 (stream basis h)) ∧
      ∀ n : Index 2, n 0 = 0 → stream basis h n = boundary basis h n :=
  ⟨stream_pde basis h, stream_slice basis h⟩

/-! ### Agreement with polynomial profiles -/

/-- `x²` has raw EGF coefficients `(0, 0, 2, 0, …)` and heat stream `x² + 2t`,
exactly the polynomial one. -/
example (basis : Basis) :
    stream basis (ofPolynomial (_root_.Polynomial.X ^ 2)) =
        Heat.stream basis (_root_.Polynomial.X ^ 2) ∧
      boundary basis (ofPolynomial (_root_.Polynomial.X ^ 2)) =
        Heat.boundary basis (_root_.Polynomial.X ^ 2) :=
  ⟨stream_ofPolynomial basis _, boundary_ofPolynomial basis _⟩

example : ofPolynomial (_root_.Polynomial.X ^ 2 : Heat.Profile) 2 = 2 := by
  simp [ofPolynomial, _root_.Polynomial.coeff_X_pow]

/-- Changing the profile changes the stream: the `e^x` heat stream does not
carry the zero profile on its slice. -/
example (basis : Basis) : stream basis g ≠ stream basis (fun _ => 0) := by
  intro same
  have h := congrFun (congrArg (decode basis) same) 0
  simp [series, g, factorial] at h

/-! ### A violated bound gives no certificate -/

/-- `g_j = 2^j` claims `M = ρ = 1` and fails at `j = 1`. -/
example : ¬ ProfileBound (fun j => 2 ^ j) 1 1 := by
  intro h
  have := h 1
  norm_num at this

/-- `g_j = j!·4^j`: the profile `1/(1 − 4x)`, radius of convergence `1/4`. -/
def hostile : ℕ → ℚ := fun j => (j.factorial : ℚ) * 4 ^ j

private theorem single_one_apply_zero (k : ℕ) : (Finsupp.single (1 : Fin 2) k) 0 = 0 := by
  simp

/-- At `(t, x) = (0, 1/2)` its heat series diverges: the terms along `t`-degree
`0` are `4^k · (1/2)^k = 2^k`. -/
theorem hostile_diverges (basis : Basis) :
    ¬ Summable (seriesTerm basis (stream basis hostile) ![0, 1 / 2]) := by
  intro summable
  have along :=
    (summable.comp_injective (Finsupp.single_injective (1 : Fin 2))).tendsto_atTop_zero
  have big : ∀ k, (seriesTerm basis (stream basis hostile) ![0, 1 / 2] ∘
      Finsupp.single (1 : Fin 2)) k = 2 ^ k := by
    intro k
    simp only [Function.comp_apply, seriesTerm, decode_stream, series, hostile, factorial,
      Fin.prod_univ_two, single_one_apply_zero, Finsupp.single_eq_same, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_zero, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have : ((k.factorial : ℚ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [mul_div_cancel_left₀ _ this]
    push_cast
    rw [← mul_pow]
    norm_num
  rw [funext big] at along
  have := along.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨k, hk⟩ := this.exists
  linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num)]

/-- No certificate of any majorant covers `(0, 1/2)`. -/
theorem hostile_uncertifiable (basis : Basis) (c : TailCertificate basis (stream basis hostile)) :
    ¬ c.box.Mem ![0, 1 / 2] :=
  fun mem => hostile_diverges basis (c.summable_norm mem).of_norm

/-- Hence no profile bound with `ρ = 1` holds for it, whatever `M` is claimed. -/
theorem hostile_not_bounded (M : ℚ) (hM : 0 ≤ M) : ¬ ProfileBound hostile M 1 := by
  intro bound
  refine hostile_uncertifiable .ogf
    (certificate .ogf hM (by norm_num) bound box ?_) ?_
  · exact inside
  · intro i
    fin_cases i <;> norm_num [certificate, box]

/-! ### Boxes on or beyond the radii are rejected -/

/-- `r_x = ρ`: on the spatial radius. -/
def onRadius : Box 2 := ⟨![1 / 2, 1], fun i => by fin_cases i <;> norm_num⟩

/-- `r_t = 2 > ρ² = 1`: beyond the time radius. -/
def beyond : Box 2 := ⟨![2, 1 / 2], fun i => by fin_cases i <;> norm_num⟩

example : ¬ ∀ i, onRadius.radius i < majorant.radius i := by
  decide +kernel

example : ¬ ∀ i, beyond.radius i < majorant.radius i := by
  decide +kernel

/-- The time radius is `ρ²`, not `ρ`: with `ρ = 1/2`, `r_t = 1/3` is rejected
even though `1/3 < ρ`. -/
example : ¬ (∀ i, (⟨![1 / 3, 1 / 4], fun i => by fin_cases i <;> norm_num⟩ : Box 2).radius i <
    (heatMajorant 1 (1 / 2) (by norm_num) (by norm_num)).radius i) := by
  rw [inside_iff]
  norm_num

/-! ### Exponential sums -/

/-- `e^x` as an exponential sum is the profile above. -/
example : expSum [(1, 1)] = g := by
  funext j; simp [expSum, g]

/-- `cosh x = (e^x + e^(−x))/2`: raw coefficients alternate `1, 0, 1, 0, …`. -/
example : expSum [(1 / 2, 1), (1 / 2, -1)] 3 = 0 ∧ expSum [(1 / 2, 1), (1 / 2, -1)] 4 = 1 := by
  decide +kernel

/-- The fit check refuses a rate too large for the radius: `e^(2x)` at `ρ = 1`. -/
example : expSumFits [(1, 2)] 1 = false := by decide +kernel

/-- `cosh x` has weight `1/2 + 1/2 = 1` and fits `ρ = 1`, so its certified
profile bound is the `e^x` one. -/
example : ProfileBound (expSum [(1 / 2, 1), (1 / 2, -1)]) 1 1 := by
  have h := profileBound_expSum [((1 : ℚ) / 2, (1 : ℚ)), (1 / 2, -1)] (ρ := 1) (by norm_num)
    (by decide +kernel)
  have weight : expSumWeight [((1 : ℚ) / 2, (1 : ℚ)), (1 / 2, -1)] = 1 := by decide +kernel
  rwa [weight] at h

/-- An `ε` below the certified bound has no proof by this route: the side
condition is false. -/
example : ¬ tailBound (heatMajorant (expSumWeight [(1, 1)]) 1 (expSumWeight_nonneg _)
    (by decide +kernel)) box window ≤ 1 / 20000 := by
  decide +kernel

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Streams.AnalyticHeat.coeffs_profile'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.coeffs_profile
/--
info: 'GimleLean.Streams.AnalyticHeat.profile_coeffs'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.profile_coeffs
/--
info: 'GimleLean.Streams.AnalyticHeat.stream_egf_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.stream_egf_apply
/--
info: 'GimleLean.Streams.AnalyticHeat.stream_ogf_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.stream_ogf_apply
/--
info: 'GimleLean.Streams.AnalyticHeat.boundary_egf_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.boundary_egf_apply
/--
info: 'GimleLean.Streams.AnalyticHeat.decode_boundary_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.decode_boundary_apply
/--
info: 'GimleLean.Streams.AnalyticHeat.stream_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.stream_pde
/--
info: 'GimleLean.Streams.AnalyticHeat.stream_slice'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.stream_slice
/--
info: 'GimleLean.Streams.AnalyticHeat.boundary_ofPolynomial'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.boundary_ofPolynomial
/--
info: 'GimleLean.Streams.AnalyticHeat.stream_ofPolynomial'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.stream_ofPolynomial
/--
info: 'GimleLean.Streams.AnalyticHeat.inside_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.inside_iff
/--
info: 'GimleLean.Streams.AnalyticHeat.majorizes_stream'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.majorizes_stream
/--
info: 'GimleLean.Streams.AnalyticHeat.certificate_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.certificate_error
/--
info: 'GimleLean.Streams.AnalyticHeat.truncationBound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.truncationBound
/--
info: 'GimleLean.Streams.AnalyticHeat.analyticField_stream'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.analyticField_stream
/--
info: 'GimleLean.Streams.AnalyticHeat.windowField_stream'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.windowField_stream
/--
info: 'GimleLean.Streams.AnalyticHeat.profileBound_expSum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.AnalyticHeat.profileBound_expSum
/--
info: 'GimleLeanTest.Streams.AnalyticHeat.bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.AnalyticHeat.bound
/--
info: 'GimleLeanTest.Streams.AnalyticHeat.hasSum_field'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.AnalyticHeat.hasSum_field
/--
info: 'GimleLeanTest.Streams.AnalyticHeat.analyticField_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.AnalyticHeat.analyticField_eq
/--
info: 'GimleLeanTest.Streams.AnalyticHeat.exp_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.AnalyticHeat.exp_bound
/--
info: 'GimleLeanTest.Streams.AnalyticHeat.hostile_uncertifiable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.AnalyticHeat.hostile_uncertifiable
/--
info: 'GimleLeanTest.Streams.AnalyticHeat.hostile_not_bounded'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Streams.AnalyticHeat.hostile_not_bounded

end GimleLeanTest.Streams.AnalyticHeat
