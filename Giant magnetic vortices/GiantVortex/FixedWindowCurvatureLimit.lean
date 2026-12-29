module

public import GiantVortex.ClampedRadiusReciprocal
public import GiantVortex.CompactUniformArithmetic
import Mathlib.Tactic.Linarith

/-! Every fixed-window curvature power tends uniformly to zero. This keeps
the literal Langer correction and its derivatives until taking their limits. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ProfileCompactness

theorem tendstoUniformlyOn_inward_reciprocal
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hRinf : Tendsto R atTop atTop) (L M : ℝ) :
    TendstoUniformlyOn (fun j η => (R j - η)⁻¹) (fun _ => (0 : ℝ))
      atTop (Icc L M) := by
  have h := ((tendstoUniformly_clamped_reciprocal R hR hRinf).comp
    (fun η : ℝ => -η)).tendstoUniformlyOn (s := Icc L M)
  apply h.congr
  filter_upwards [hRinf.eventually (eventually_ge_atTop (2 * |M| + 1))] with j hj
  intro η hη
  have hh : -R j / 2 ≤ -η := by linarith only [hj, hη.2, le_abs_self M]
  simp only [Function.comp_def, max_eq_left hh, sub_eq_add_neg]

theorem tendstoUniformlyOn_inward_inverse_power
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hRinf : Tendsto R atTop atTop)
    (L M c : ℝ) (k : ℕ) (hk : k ≠ 0) :
    TendstoUniformlyOn (fun j η => c / (R j - η) ^ k) (fun _ => (0 : ℝ))
      atTop (Icc L M) := by
  have h := CompactUniformArithmetic.comp_real isCompact_Icc
    (tendstoUniformlyOn_inward_reciprocal R hR hRinf L M) continuousOn_const
    (continuous_const.mul (continuous_id.pow k) : Continuous (fun z : ℝ => c * z ^ k))
  change TendstoUniformlyOn (fun j η => c * ((R j - η)⁻¹) ^ k)
    (fun _ => c * (0 : ℝ) ^ k) atTop (Icc L M) at h
  simpa only [zero_pow hk, mul_zero, div_eq_mul_inv, inv_pow] using h

end GiantVortex.ProfileCompactness
end
