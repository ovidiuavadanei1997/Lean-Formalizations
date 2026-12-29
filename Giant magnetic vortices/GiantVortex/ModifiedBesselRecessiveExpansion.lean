module

public import GiantVortex.ModifiedBesselKEquations
public import GiantVortex.HyperbolicLaplaceGaussianBounds
public import GiantVortex.HyperbolicLaplaceSubstitution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative leading term for the orders zero and one recessive modes.
The Gaussian Jacobian lies between the two moment factors. -/

public section
open Set Filter MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem integrable_K_gaussian_jacobian {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.cosh (t / 2) * Real.exp (-x * Real.cosh t)) (Ioi 0) := by
  refine (HyperbolicLaplace.integrable_cosh_pow_exp hx 1).mono' (by fun_prop)
    (Eventually.of_forall (fun t => ?_))
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.cosh_pos _) (Real.exp_pos _)), pow_one]
  exact mul_le_mul_of_nonneg_right (Real.cosh_le_cosh.mpr (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_nonneg t])) (Real.exp_pos _).le

/-- The change of variable v = sinh(t/2) exactly removes the nonquadratic phase. -/
theorem K_gaussian_jacobian {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), Real.cosh (t / 2) * Real.exp (-x * Real.cosh t)) =
      Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) := by
  let f : ℝ → ℝ := fun t => Real.sinh (t / 2)
  let df : ℝ → ℝ := fun t => Real.cosh (t / 2) * (1 / 2)
  let g : ℝ → ℝ := fun v => (2 * Real.exp (-x)) * Real.exp (-(2 * x) * v ^ 2)
  have he : (fun t => (g ∘ f) t * df t) =
      fun t => Real.cosh (t / 2) * Real.exp (-x * Real.cosh t) := by
    funext t
    have hc : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
      have h := Real.cosh_two_mul (t / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_sq] at h
      linarith only [h]
    dsimp only [Function.comp_apply, f, df, g]
    rw [hc, show -x * (1 + 2 * Real.sinh (t / 2) ^ 2) =
      -x + -(2 * x) * Real.sinh (t / 2) ^ 2 by ring, Real.exp_add]
    ring
  have hd (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : HasDerivWithinAt f (df t) (Ioi t) t :=
    ((hasDerivAt_id' t).div_const 2).sinh.hasDerivWithinAt
  have hi : IntegrableOn g (f '' Ici (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (mul_pos (by norm_num : (0 : ℝ) < 2) hx)).const_mul
      (2 * Real.exp (-x))).integrableOn
  have h := integral_comp_mul_deriv_Ioi (a := 0) (f := f) (f' := df) (g := g)
    (by unfold f; fun_prop)
    (HyperbolicLaplace.tendsto_sinh_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    hd (by unfold g; fun_prop) hi
    (by rw [he, integrableOn_Ici_iff_integrableOn_Ioi]; exact integrable_K_gaussian_jacobian hx)
  rw [he, show f 0 = 0 by simp [f]] at h
  rw [h]
  unfold g
  rw [integral_const_mul, integral_gaussian_Ioi]
  ring

/-- The two moments bracket the Gaussian exactly. Their separation is
bounded by the order-one recurrence. -/
theorem K_gaussian_sandwich (x : Ioi (0 : ℝ)) :
    let L := Real.sqrt (Real.pi / (2 * (x : ℝ))) * Real.exp (-(x : ℝ))
    K 0 x ≤ L ∧ L ≤ K 1 x ∧ K 1 x - K 0 x ≤ K 1 x / (x : ℝ) := by
  intro L
  have h0 := HyperbolicLaplace.integrable_cosh_pow_exp x.property 0
  have h1 := HyperbolicLaplace.integrable_cosh_pow_exp x.property 1
  have h2 := HyperbolicLaplace.integrable_cosh_pow_exp x.property 2
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have hg := integrable_K_gaussian_jacobian x.property
  have hhalf (t : ℝ) : Real.cosh (t / 2) ≤ Real.cosh t := Real.cosh_le_cosh.mpr (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_nonneg t])
  refine ⟨?_, ?_, ?_⟩
  · unfold L
    rw [K_zero_eq_integral, ← K_gaussian_jacobian x.property]
    exact setIntegral_mono_on h0 hg measurableSet_Ioi (fun t _ =>
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_cosh _))
  · unfold L
    rw [K_one_eq_integral, ← K_gaussian_jacobian x.property]
    exact setIntegral_mono_on hg h1 measurableSet_Ioi (fun t _ =>
      mul_le_mul_of_nonneg_right (hhalf t) (Real.exp_pos _).le)
  · have h := setIntegral_mono_on h1 h2 measurableSet_Ioi (fun t _ =>
      mul_le_mul_of_nonneg_right (show Real.cosh t ≤ Real.cosh t ^ 2 by
        rw [sq]
        exact le_mul_of_one_le_left (Real.cosh_pos _).le (Real.one_le_cosh _)) (Real.exp_pos _).le)
    rw [← K_one_eq_integral x, moment_two_eq_K_zero_add_K_one_div x] at h
    linarith only [h]

theorem K_gaussian_relative (x : Ioi (0 : ℝ)) (hx : 2 ≤ (x : ℝ)) :
    let L := Real.sqrt (Real.pi / (2 * (x : ℝ))) * Real.exp (-(x : ℝ))
    |K 0 x - L| ≤ 2 / (x : ℝ) * L ∧ |K 1 x - L| ≤ 2 / (x : ℝ) * L := by
  intro L
  obtain ⟨h0, h1, hd⟩ := K_gaussian_sandwich x
  have hk : K 1 x / (x : ℝ) ≤ K 1 x / 2 :=
    div_le_div_of_nonneg_left (K_pos 1 x).le (by norm_num) hx
  have hu : K 1 x ≤ 2 * L := by linarith only [hk, h0, hd]
  have hgap : K 1 x - K 0 x ≤ 2 / (x : ℝ) * L := hd.trans (by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu x.property.le)
  exact ⟨(abs_le.mpr ⟨by linarith only [hgap, h1], by linarith only [hgap, h0, h1]⟩),
    abs_le.mpr ⟨by linarith only [hgap, h0, h1], by linarith only [hgap, h0]⟩⟩

end GiantVortex.ModifiedBessel
end
