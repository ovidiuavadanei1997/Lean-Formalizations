module

public import GiantVortex.BesselShiftedValueComparison
public import GiantVortex.ModifiedBesselRecessiveRemainder
public import GiantVortex.SaturatingBesselWeight
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import GiantVortex.ExteriorBesselLinearModes
import GiantVortex.CoreWKBSquareRootJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Saturating comparison through second derivatives for the two normalized
recessive Bessel modes. The first derivative uses the relative remainder,
while the second uses the translated radial equation. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

private theorem product_remainder_bound {q u p dp r dr : ℝ} (hq : 0 < q)
    (hu : 0 < u) (hx : 2 ≤ q * u) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : |r| + q * u * |dr| ≤ 6 / (q * u)) :
    |dp * (1 + r) + p * (dr * q)| ≤ 4 * |dp| + 3 * (1 / u) := by
  have hb : |r| + q * u * |dr| ≤ 3 := hr.trans
    ((div_le_iff₀ (mul_pos hq hu)).mpr (by linarith only [hx]))
  have hv : |1 + r| ≤ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hb, mul_nonneg (mul_pos hq hu).le (abs_nonneg dr)]
  have hd : |dr * q| ≤ 3 * (1 / u) := by
    rw [abs_mul, abs_of_pos hq, ← mul_div_assoc, mul_one, le_div_iff₀ hu]
    linarith only [hb, abs_nonneg r]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans hd

/-- Differentiate the identity exp(qz)b(z) = p(z)(1+r(q(R+z))) on a
neighborhood of y. Only the estimate for r at the center needs a large argument. -/
private theorem scaled_mode_derivative {K q R y : ℝ} (hK : 1 ≤ K) (hq : 0 < q)
    (hR : 1 ≤ R) (hy : K ≤ y) (hx : 2 ≤ q * (R + y)) (ν : Fin 2) :
    let A := Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R)
    let b := fun z : ℝ => A * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * (R + z)) * Real.cosh t)
    |deriv (fun z => Real.exp (q * z) * b z) y| ≤
      4 * (K + 2) * min ((1 + y - K) / (R + K)) 1 := by
  intro A b
  let F := fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-z * Real.cosh t)
  let L := fun z : ℝ => Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z)
  let r := fun z => F z / L z - 1
  let p := fun z : ℝ => Real.sqrt (R / (R + z))
  let X := fun z => q * (R + z)
  have hy0 := zero_lt_one.trans_le (hK.trans hy)
  have hR0 := zero_lt_one.trans_le hR
  have hu := add_pos hR0 hy0
  have hjet := K_relative_remainder_jet ⟨X y, mul_pos hq hu⟩ hx ν
  have hr : DifferentiableAt ℝ r (X y) := hjet.2.1
  have hp : DifferentiableAt ℝ p y := by
    have h := CoreWKB.radius_prefactor_hasDerivAt hR0 (show -y < R by linarith only [hu])
    simpa only [p, Function.comp_def, Pi.neg_apply, sub_neg_eq_add]
      using (h.comp y (hasDerivAt_id' y).neg).differentiableAt
  have heq : (fun z => Real.exp (q * z) * b z) =ᶠ[𝓝 y]
      (fun z => p z * (1 + r (X z))) := by
    filter_upwards [Ioi_mem_nhds hy0] with z hz
    have hX : 0 < X z := mul_pos hq (add_pos hR0 hz)
    have hL : 0 < L (X z) := by unfold L; positivity
    have hlead : Real.exp (q * z) * (A * L (X z)) = p z :=
      leading_radial_factor q R z hq hR0 (le_of_lt hz)
    have hf : L (X z) * (1 + r (X z)) = F (X z) := by
      unfold r
      rw [add_sub_cancel, mul_div_cancel₀ _ hL.ne']
    change Real.exp (q * z) * (A * F (X z)) = p z * (1 + r (X z))
    rw [← hlead, mul_assoc (Real.exp (q * z)), mul_assoc A, hf]
  have hX : HasDerivAt X q y := by
    simpa only [X, mul_one] using ((hasDerivAt_id' y).const_add R).const_mul q
  have hdiff := hp.hasDerivAt.mul ((hr.hasDerivAt.comp y hX).const_add 1)
  rw [(hdiff.congr_of_eventuallyEq heq).deriv]
  have hb := product_remainder_bound (p := p y) (dp := deriv p y)
    (r := r (X y)) (dr := deriv r (X y)) hq hu hx (Real.sqrt_nonneg _)
    (radial_factor_error hR0 hy0.le).1 hjet.2.2
  refine hb.trans ?_
  have hw : |p y - 1| + |deriv p y| + 1 / (R + y) ≤
      (K + 2) * min ((1 + y - K) / (R + K)) 1 :=
    saturating_weight_profile K R y hK hR hy
  linarith only [hw, abs_nonneg (p y - 1), one_div_pos.mpr hu]

private theorem planar_exp_deriv (q y : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (q * z)) (q * Real.exp (q * y)) y := by
  simpa only [mul_one, mul_comm q (Real.exp _)] using ((hasDerivAt_id' y).const_mul q).exp

private theorem scaled_difference_derivative {b : ℝ → ℝ} {y : ℝ}
    (hb : DifferentiableAt ℝ b y) (q : ℝ) :
    Real.exp (q * y) * deriv (fun z => b z - Real.exp (-q * z)) y =
      deriv (fun z => Real.exp (q * z) * b z) y -
        q * (Real.exp (q * y) * b y - 1) := by
  have he : Real.exp (q * y) * Real.exp (-q * y) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [(hb.hasDerivAt.fun_sub (planar_exp_deriv (-q) y)).deriv,
    ((planar_exp_deriv q y).fun_mul hb.hasDerivAt).deriv]
  linarith only [congrArg (fun z : ℝ => q * z) he]

private theorem difference_second_equation {b : ℝ → ℝ} {R y q a : ℝ}
    (hu : 0 < R + y) (hb : ∀ z, 0 < R + z → DifferentiableAt ℝ b z)
    (hode : HasDerivAt (deriv b) ((-1 / (R + y)) * deriv b y + (q ^ 2 + a) * b y) y) :
    deriv (deriv (fun z => b z - Real.exp (-q * z))) y =
      q ^ 2 * (b y - Real.exp (-q * y)) + (-1 / (R + y)) * deriv b y + a * b y := by
  have heq : deriv (fun z => b z - Real.exp (-q * z)) =ᶠ[𝓝 y]
      (fun z => deriv b z - -q * Real.exp (-q * z)) := by
    filter_upwards [Ioi_mem_nhds (show -R < y by linarith only [hu])] with z hz
    exact ((hb z (by linarith only [show -R < z from hz])).hasDerivAt.fun_sub
      (planar_exp_deriv (-q) z)).deriv
  have h := hode.fun_sub ((planar_exp_deriv (-q) y).const_mul (-q))
  rw [(h.congr_of_eventuallyEq heq).deriv]
  ring

private theorem value_error_bound {K ρ q R y b : ℝ} (hK : 1 ≤ K) (hρ : 0 < ρ)
    (hq : ρ ≤ q) (hR : 1 ≤ R) (hy : K ≤ y)
    (hb : |Real.exp (q * y) * b - 1| ≤ (2 / q + y) / (R + y)) :
    Real.exp (q * y) * |b - Real.exp (-q * y)| ≤
      (2 / ρ + K) * min ((1 + y - K) / (R + K)) 1 := by
  have he : Real.exp (q * y) * Real.exp (-q * y) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hu : 0 < R + y := by linarith only [hR, hK, hy]
  rw [← Real.abs_exp (q * y), ← abs_mul, mul_sub, he]
  refine hb.trans ?_
  rw [add_div, add_mul]
  refine add_le_add ?_ (saturating_weight_fraction K R y hK hR hy)
  rw [div_eq_mul_one_div (2 / q)]
  exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hρ hq)
    (saturating_weight_reciprocal K R y hK hR hy) (one_div_pos.mpr hu).le (by positivity)

private theorem first_error_bound {q y D V : ℝ} {b : ℝ → ℝ} (hq : 0 < q)
    (hq4 : q ≤ 4) (hb : DifferentiableAt ℝ b y)
    (hval : Real.exp (q * y) * |b y - Real.exp (-q * y)| ≤ V)
    (hd : |deriv (fun z => Real.exp (q * z) * b z) y| ≤ D) :
    Real.exp (q * y) * |deriv (fun z => b z - Real.exp (-q * z)) y| ≤ D + 4 * V := by
  have he : Real.exp (q * y) * Real.exp (-q * y) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [← Real.abs_exp (q * y), ← abs_mul, mul_sub, he] at hval
  rw [← Real.abs_exp (q * y), ← abs_mul, scaled_difference_derivative hb q]
  refine (abs_sub _ _).trans (add_le_add hd ?_)
  rw [abs_mul, abs_of_pos hq]
  exact mul_le_mul hq4 hval (abs_nonneg _) (by norm_num)

private theorem second_error_bound {q u b db d σ V B w : ℝ} (ν : Fin 2)
    (hq : 0 < q) (hq4 : q ≤ 4) (hu : 1 ≤ u) (hσ : 0 ≤ σ) (hw : 1 / u ≤ w)
    (hval : σ * |d| ≤ V) (hb : σ * |b| ≤ B) (hdb : σ * |db| ≤ 4 * B) :
    σ * |q ^ 2 * d + (-1 / u) * db + ((ν.val : ℝ) ^ 2 / u ^ 2) * b| ≤
      16 * V + 5 * B * w := by
  have hu0 := zero_lt_one.trans_le hu
  have hq2 : |q ^ 2| ≤ 16 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ hq.le hq4 2).trans (by norm_num)
  have hP : |-1 / u| ≤ w := by rw [abs_div, abs_neg, abs_one, abs_of_pos hu0]; exact hw
  have hQ : |(ν.val : ℝ) ^ 2 / u ^ 2| ≤ w := by
    have hν : (ν.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ν.isLt
    have hν2 : (ν.val : ℝ) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (Nat.cast_nonneg ν.val) hν 2
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div₀ zero_le_one hν2 hu0 (by nlinarith only [hu])).trans hw
  have hmul {x v A T : ℝ} (hx : |x| ≤ A) (hv : σ * |v| ≤ T) :
      σ * |x * v| ≤ A * T := by
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul hx hv (mul_nonneg hσ (abs_nonneg _)) ((abs_nonneg _).trans hx)
  have hsum (x y : ℝ) : σ * |x + y| ≤ σ * |x| + σ * |y| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hσ
  refine (hsum _ _).trans ?_
  calc
    _ ≤ 16 * V + w * (4 * B) + w * B :=
      add_le_add ((hsum _ _).trans (add_le_add (hmul hq2 hval) (hmul hP hdb))) (hmul hQ hb)
    _ = _ := by ring

/-- On the full exterior ray, a common constant controls the scaled difference
of each of the two literal radial modes from the planar exponential through
two derivatives. Only the cutoff and a lower bound for the rate enter it. -/
theorem exists_uniform_saturating_mode_jets (K ρ : ℝ) (hK : 1 ≤ K) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ρ ≤ q → q ≤ 4 → ∀ R : ℝ, 1 ≤ R → 2 ≤ q * R →
      ∀ ν : Fin 2, ∀ y : ℝ, K ≤ y → ∀ j : ℕ, j ≤ 2 →
      Real.exp (q * y) * |iteratedDeriv j (fun z : ℝ =>
        Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) *
          (∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val *
            Real.exp (-(q * (R + z)) * Real.cosh t)) - Real.exp (-q * z)) y| ≤
        C * min ((1 + y - K) / (R + K)) 1 := by
  let B := (Real.exp 9 * Real.sqrt Real.pi) * Real.sqrt (2 / Real.pi)
  let V := 2 / ρ + K
  let C := 21 * V + 4 * (K + 2) + 5 * B
  have hK0 := zero_lt_one.trans_le hK
  have hB : 0 < B := by unfold B; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro q hρq hq4 R hR hqR ν y hy j hj
  let A := Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R)
  let b := fun z : ℝ => A * ∫ t in Ioi (0 : ℝ),
    Real.cosh t ^ ν.val * Real.exp (-(q * (R + z)) * Real.cosh t)
  let w := min ((1 + y - K) / (R + K)) 1
  have hq := hρ.trans_le hρq
  have hR0 := zero_lt_one.trans_le hR
  have hy0 := hK0.trans_le hy
  have hu : 1 ≤ R + y := hR.trans (le_add_of_nonneg_right hy0.le)
  have hu0 := zero_lt_one.trans_le hu
  have hx : 2 ≤ q * (R + y) :=
    hqR.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy0.le) hq.le)
  have hw : 1 / (R + y) ≤ w := saturating_weight_reciprocal K R y hK hR hy
  have hw0 := (one_div_pos.mpr hu0).le.trans hw
  have hb (z : ℝ) (hz : 0 < R + z) : DifferentiableAt ℝ b z :=
    (hasDerivAt_scaled_translated_moment hq hz A ν.val).differentiableAt
  have hval : Real.exp (q * y) * |b y - Real.exp (-q * y)| ≤ V * w :=
    value_error_bound hK hρ hρq hR hy (shifted_value_comparison hq hR0 hy0.le hx ν)
  change Real.exp (q * y) * |iteratedDeriv j (fun z => b z - Real.exp (-q * z)) y| ≤ C * w
  interval_cases j
  · rw [iteratedDeriv_zero]
    exact hval.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [hV, hK, hB]) hw0)
  · rw [iteratedDeriv_one]
    have hd : |deriv (fun z => Real.exp (q * z) * b z) y| ≤ 4 * (K + 2) * w :=
      scaled_mode_derivative hK hq hR hy hx ν
    refine (first_error_bound hq hq4 (hb y hu0) hval hd).trans ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith only [hV, hB]) hw0
  · have hode := renormalized_mode_second_ode ⟨q, hq⟩ R y hu0 ν
    have he := difference_second_equation (q := q) (a := (ν.val : ℝ) ^ 2 / (R + y) ^ 2)
      hu0 hb hode
    obtain ⟨h0, h1⟩ := renormalized_mode_first_bounds ⟨q, hq⟩ hq4 R y hR0 hy0.le
      (by linarith only [hqR]) ν
    rw [iteratedDeriv_succ, iteratedDeriv_one, he]
    refine (second_error_bound (B := B) ν hq hq4 hu (Real.exp_pos _).le hw hval h0 h1).trans ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith only [hV, hK]) hw0

end GiantVortex.ModifiedBessel
end
