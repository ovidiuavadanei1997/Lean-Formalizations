module

public import GiantVortex.OriginPowerL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Square-integral control on the unit origin interval from nonnegative powers. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialOrigin

theorem unit_power_memLp_and_integral_sq_le {f : ℝ → ℝ} {A σ : ℝ}
    (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hf : ContinuousOn f (Ioi 0))
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A * r ^ σ) :
    MemLp f 2 (volume.restrict (Ioc 0 1)) ∧
      (∫ r in Ioc (0 : ℝ) 1, f r ^ 2) ≤ A ^ 2 := by
  refine ⟨memLp_two_Ioc_of_power_bound zero_le_one (by linarith only [hσ]) hA hf hbound, ?_⟩
  have hbound₀ : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A :=
    fun r hr => (hbound r hr).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hr.1.le hr.2 hσ) hA).trans_eq (mul_one A))
  have hs : ∀ r ∈ Ioc (0 : ℝ) 1, ‖f r ^ 2‖ ≤ A ^ 2 := fun r hr => by
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
      (sq_le_sq₀ (abs_nonneg (f r)) hA).mpr (hbound₀ r hr)
  exact (le_abs_self _).trans (by
    simpa using norm_setIntegral_le_of_norm_le_const
      (by simp : volume (Ioc (0 : ℝ) 1) < ⊤) hs)

end GiantVortex.RadialOrigin
end
