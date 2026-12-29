module

public import GiantVortex.ModifiedBesselRecessiveExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A quantitative derivative bound for the relative error in the large
positive argument expansion of the two K modes. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

theorem moment_three_eq_K_one_add (x : Ioi (0 : ℝ)) :
    (∫ t in Ioi (0 : ℝ), Real.cosh t ^ 3 * Real.exp (-(x : ℝ) * Real.cosh t)) =
      K 1 x + K 0 x / (x : ℝ) + 2 * K 1 x / (x : ℝ) ^ 2 := by
  have he :
      deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t))
        =ᶠ[𝓝 (x : ℝ)] (fun z : ℝ =>
          -(∫ t in Ioi (0 : ℝ), Real.cosh t ^ 2 * Real.exp (-z * Real.cosh t))) := by
    filter_upwards [Ioi_mem_nhds x.property] with y hy
    simpa only [pow_one] using (HyperbolicLaplace.hasDerivAt_moment hy 1).deriv
  have h := (HyperbolicLaplace.hasDerivAt_moment x.property 2).neg
  exact (neg_neg _).symm.trans ((h.congr_of_eventuallyEq he).unique
    (hasDerivAt_deriv_integral_K_one x))

/-- The nonnegative second central moment controls the cancellation in the
derivative. Multiplying its integrand by 1 + cosh gives an exact upper bound. -/
theorem K_central_moment_bounds (x : Ioi (0 : ℝ)) :
    let D := 2 * (K 0 x - K 1 x) + K 1 x / (x : ℝ)
    0 ≤ D ∧ D ≤ 2 * K 1 x / (x : ℝ) ^ 2 := by
  intro D
  let M := fun (k : ℕ) (t : ℝ) => Real.cosh t ^ k * Real.exp (-(x : ℝ) * Real.cosh t)
  have hi (k : ℕ) : IntegrableOn (M k) (Ioi 0) :=
    HyperbolicLaplace.integrable_cosh_pow_exp x.property k
  have hc (k : ℕ) :
      2 * (∫ t in Ioi (0 : ℝ), M (k+1) t) ≤
        (∫ t in Ioi (0 : ℝ), M (k+2) t) + ∫ t in Ioi (0 : ℝ), M k t := by
    rw [← integral_const_mul, ← integral_add (hi (k+2)) (hi k)]
    apply setIntegral_mono_on ((hi (k+1)).const_mul 2) ((hi (k+2)).add (hi k)) measurableSet_Ioi
    intro t _
    dsimp only [M, Pi.add_apply]
    rw [pow_succ, pow_succ, pow_succ]
    have hn := mul_nonneg (mul_nonneg (pow_nonneg (Real.cosh_pos t).le k)
      (sq_nonneg (Real.cosh t - 1))) (Real.exp_pos (-(x : ℝ) * Real.cosh t)).le
    linarith only [hn]
  have h0 := hc 0
  have h1 := hc 1
  norm_num only [M, pow_zero, pow_one, one_mul] at h0 h1
  rw [← K_zero_eq_integral x, ← K_one_eq_integral x, moment_two_eq_K_zero_add_K_one_div x] at h0
  rw [← K_one_eq_integral x, moment_two_eq_K_zero_add_K_one_div x, moment_three_eq_K_one_add x] at h1
  have hle : K 0 x / (x : ℝ) ≤ K 1 x / (x : ℝ) :=
    div_le_div_of_nonneg_right ((K_gaussian_sandwich x).1.trans
      (K_gaussian_sandwich x).2.1) x.property.le
  unfold D
  exact ⟨by linarith only [h0], by linarith only [h1, hle]⟩

theorem hasDerivAt_K_leading {x : ℝ} (hx : 0 < x) :
    let L := fun z : ℝ => Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z)
    HasDerivAt L (-(1 + 1 / (2 * x)) * L x) x := by
  intro L
  have hp : 0 < Real.pi / (2 * x) := by positivity
  have hs : HasDerivAt (fun z : ℝ => Real.sqrt (Real.pi / (2 * z)))
      (-(1 / (2 * x)) * Real.sqrt (Real.pi / (2 * x))) x := by
    have h := ((hasDerivAt_const x Real.pi).div ((hasDerivAt_id' x).const_mul 2)
      (by positivity)).sqrt hp.ne'
    apply h.congr_deriv
    dsimp only [Pi.div_apply]
    have hn := Real.sqrt_pos.mpr hp
    field_simp
    rw [Real.sq_sqrt hp.le]
    field_simp
    ring
  apply (hs.mul (hasDerivAt_id' x).neg.exp).congr_deriv
  simp only [L, Pi.neg_apply]
  ring

/-- The extra factor of x on the derivative of the relative remainder
comes from the second central moment, using the exact derivative recurrences. -/
theorem K_relative_remainder_jet (x : Ioi (0 : ℝ)) (hx : 2 ≤ (x : ℝ)) (ν : Fin 2) :
    let F := fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-z * Real.cosh t)
    let L := fun z : ℝ => Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z)
    let r := fun z => F z / L z - 1
    F x = L x * (1 + r x) ∧ DifferentiableAt ℝ r x ∧
      |r x| + (x : ℝ) * |deriv r x| ≤ 6 / (x : ℝ) := by
  intro F L r
  have hx0 : 0 < (x : ℝ) := x.property
  have hL : 0 < L x := by unfold L; positivity
  have hf : DifferentiableAt ℝ F x :=
    (HyperbolicLaplace.hasDerivAt_moment hx0 ν.val).differentiableAt
  have hr : HasDerivAt r
      ((deriv F x + (1 + 1 / (2 * (x : ℝ))) * F x) / L x) x := by
    refine ((hf.hasDerivAt.div (hasDerivAt_K_leading hx0) hL.ne').sub_const 1).congr_deriv ?_
    dsimp only [L] at hL ⊢
    field_simp
    ring
  refine ⟨by unfold r; field_simp; ring, hr.differentiableAt, ?_⟩
  have hval : |F x - L x| ≤ 2 / (x : ℝ) * L x := by
    fin_cases ν
    · simpa only [F, L, Fin.val_zero, pow_zero, one_mul, K_zero_eq_integral] using
        (K_gaussian_relative x hx).1
    · simpa only [F, L, Fin.val_one, pow_one, K_one_eq_integral] using
        (K_gaussian_relative x hx).2
  have hv : |r x| ≤ 2 / (x : ℝ) := by
    rw [show r x = (F x - L x) / L x by unfold r; field_simp, abs_div, abs_of_pos hL]
    exact (div_le_iff₀ hL).mpr hval
  have h1 : K 1 x ≤ 2 * L x := by
    have h := (abs_le.mp (K_gaussian_relative x hx).2).2
    have ht := mul_le_of_le_one_left hL.le ((div_le_one hx0).mpr hx)
    linarith only [h, ht]
  have hgap := (K_gaussian_sandwich x).2.2
  have hgap0 := (K_gaussian_sandwich x).1.trans (K_gaussian_sandwich x).2.1
  obtain ⟨hpos, hle⟩ := K_central_moment_bounds x
  have hu : (K 1 x - K 0 x) / (x : ℝ) ≤ K 1 x / (x : ℝ) ^ 2 := by
    simpa only [div_div, sq] using div_le_div_of_nonneg_right hgap hx0.le
  have hl := div_nonneg (sub_nonneg.mpr hgap0) hx0.le
  have hb : |deriv F x + (1 + 1 / (2 * (x : ℝ))) * F x| ≤ 4 * L x / (x : ℝ) ^ 2 := by
    have hu' := div_le_div_of_nonneg_right h1 (sq_nonneg (x : ℝ))
    have hnn := div_nonneg (K_pos 1 x).le (sq_nonneg (x : ℝ))
    simp only [div_eq_mul_inv] at hle hu' hnn
    simp only [div_eq_mul_inv] at hpos hu hl
    fin_cases ν
    · simp only [F, pow_zero, one_mul, (hasDerivAt_integral_K_zero x).deriv,
        ← K_zero_eq_integral x]
      rw [show -K 1 x + (1 + 1 / (2 * (x : ℝ))) * K 0 x =
          (2 * (K 0 x - K 1 x) + K 1 x / (x : ℝ) - (K 1 x - K 0 x) / (x : ℝ)) / 2 by
          field_simp; ring]
      simp only [div_eq_mul_inv]
      apply abs_le.mpr
      constructor <;> linarith only [hpos, hle, hu, hl, hu', hnn]
    · simp only [F, pow_one, (hasDerivAt_integral_K_one x).deriv,
        ← K_one_eq_integral x]
      rw [show -(K 0 x + K 1 x / (x : ℝ)) + (1 + 1 / (2 * (x : ℝ))) * K 1 x =
          -(2 * (K 0 x - K 1 x) + K 1 x / (x : ℝ)) / 2 by field_simp; ring]
      simp only [div_eq_mul_inv]
      apply abs_le.mpr
      constructor <;> linarith only [hpos, hle, hu', hnn]
  rw [hr.deriv, abs_div, abs_of_pos hL]
  refine (add_le_add hv (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hL.le)
    hx0.le)).trans_eq ?_
  field_simp
  ring

end GiantVortex.ModifiedBessel
end
