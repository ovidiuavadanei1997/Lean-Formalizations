module

public import GiantVortex.PositiveScalarIntegratingFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Power domination of the integrating factor from the singular lower coefficient. -/

public section
open Set
namespace GiantVortex.PositiveScalarIntegratingFactor

theorem weighted_kernel_hasDerivAt {π : ℝ → ℝ} (hπ : ContinuousOn π (Ioi 0))
    {L u : ℝ} (hL : 0 < L) (hu : 0 < u) (p : ℝ) :
    HasDerivAt (fun t => kernel π L t * t ^ (-p))
      (u ^ (-p - 1) * kernel π L u * (2 * u * π u - p)) u := by
  have hd := (kernel_hasDerivAt hπ hL hu).mul
    (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hu.ne'))
  simp only [Pi.mul_def] at hd
  convert hd using 1
  rw [Real.rpow_sub hu, Real.rpow_one]
  field_simp [hu.ne']
  ring

theorem kernel_power_bound {π : ℝ → ℝ} (hπ : ContinuousOn π (Ioi 0))
    {L U p : ℝ} (hL : 0 < L) (hU : 0 < U)
    (hbound : ∀ u ∈ Ioc 0 U, p ≤ 2 * u * π u) :
    ∀ u ∈ Ioc 0 U,
      kernel π L u ≤ (kernel π L U * U ^ (-p)) * u ^ p := by
  have hd := fun u (hu : u ∈ Ioc 0 U) => weighted_kernel_hasDerivAt hπ hL hu.1 p
  have hmono : MonotoneOn (fun u => kernel π L u * u ^ (-p)) (Ioc 0 U) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 U)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hd u (interior_subset hu)).deriv]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (interior_subset hu).1.le _)
          (kernel_pos π L u).le) (sub_nonneg.mpr (hbound u (interior_subset hu))))
  intro u hu
  have h := mul_le_mul_of_nonneg_right (hmono hu ⟨hU, le_rfl⟩ hu.2) (Real.rpow_nonneg hu.1.le p)
  rwa [mul_assoc, ← Real.rpow_add hu.1, neg_add_cancel, Real.rpow_zero, mul_one] at h

end GiantVortex.PositiveScalarIntegratingFactor
end
