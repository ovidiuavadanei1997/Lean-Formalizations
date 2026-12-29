module

public import GiantVortex.FiniteWeberModelEquation

/-! The exact reciprocal-square-root coefficient in the manuscript's error term. -/

public section
open Set
namespace GiantVortex.FiniteWeber

theorem inverse_sqrt_coefficient {a b x : ℝ} (p : ℝ → ℝ) (hab : a < b)
    (hp : ContDiffOn ℝ 2 p (Icc a b)) (hp0 : ∀ y ∈ Icc a b, 0 < p y)
    (hx : x ∈ Icc a b) :
    Real.sqrt (p x) *
      derivWithin (derivWithin (fun y => (Real.sqrt (p y))⁻¹) (Icc a b)) (Icc a b) x =
        (3 / 4 : ℝ) * (derivWithin p (Icc a b) x) ^ 2 / p x ^ 2 -
          (1 / 2 : ℝ) * derivWithin (derivWithin p (Icc a b)) (Icc a b) x / p x := by
  have h := derivWithin_model_jet p 0 1 hab hp hp0 hx
  norm_num only [model, zero_mul, Real.exp_zero, mul_one, one_mul, zero_pow, zero_add] at h
  have hm : model p a 0 1 = fun y => (Real.sqrt (p y))⁻¹ :=
    funext (fun _ => by simp only [model, zero_mul, Real.exp_zero, one_mul, mul_one])
  rw [hm] at h
  rw [h, mul_left_comm, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp0 x hx)).ne', mul_one]

end GiantVortex.FiniteWeber
end
