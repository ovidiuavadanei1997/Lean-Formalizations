module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Field

/-! Actual limits transferred through a nonvanishing normalization model. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.NormalizedModelLimits

theorem tendsto_zero_of_normalized_ratio {u D : ℝ → ℝ} {L A : ℝ}
    (hD : ∀ x : ℝ, L ≤ x → D x ≠ 0)
    (hzero : Tendsto D atTop (𝓝 0))
    (hnorm : Tendsto (fun x => u x / D x) atTop (𝓝 A)) :
    Tendsto u atTop (𝓝 0) := by
  exact (show Tendsto (fun x => (u x / D x) * D x) atTop (𝓝 0) by
      simpa only [mul_zero] using hnorm.mul hzero).congr'
    ((eventually_ge_atTop L).mono (fun x hx => div_mul_cancel₀ (u x) (hD x hx)))

theorem ratio_tendsto_one_of_common_model {u v D : ℝ → ℝ} {L : ℝ}
    (hD : ∀ x : ℝ, L ≤ x → D x ≠ 0)
    (hu : Tendsto (fun x => u x / D x) atTop (𝓝 1))
    (hv : Tendsto (fun x => v x / D x) atTop (𝓝 1)) :
    Tendsto (fun x => u x / v x) atTop (𝓝 1) := by
  have h := hu.div hv one_ne_zero
  change Tendsto (fun x => (u x / D x) / (v x / D x)) atTop (𝓝 ((1 : ℝ) / 1)) at h
  exact (show Tendsto (fun x => (u x / D x) / (v x / D x)) atTop (𝓝 1) by
      simpa only [div_one] using h).congr'
    ((eventually_ge_atTop L).mono (fun x hx => div_div_div_cancel_right₀ (hD x hx) (u x) (v x)))

end GiantVortex.NormalizedModelLimits
end
