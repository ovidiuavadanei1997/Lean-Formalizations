module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Piecewise

/-! Fundamental theorem on the positive ray, using actual one-sided traces. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem integral_positive_derivative_eq {f d : ℝ → ℝ} {c b : ℝ}
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (d x) x)
    (hi : IntegrableOn d (Ioi 0)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 c))
    (hinf : Tendsto f atTop (𝓝 b)) : (∫ x in Ioi (0 : ℝ), d x) = b - c := by
  have heq : ∀ x ∈ Ioi (0 : ℝ), Function.update f 0 c =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Function.update_of_ne (ne_of_gt hy) c f
  have hcont : ContinuousWithinAt (Function.update f 0 c) (Ici 0) 0 := by
    have hs : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext x
      simp [lt_iff_le_and_ne, ne_comm]
    rw [continuousWithinAt_update_same, hs]
    exact h0
  have hinf' : Tendsto (Function.update f 0 c) atTop (𝓝 b) := hinf.congr' (by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    exact (Function.update_of_ne (ne_of_gt hy) c f).symm)
  simpa only [Function.update_self] using integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun x hx => (hd x hx).congr_of_eventuallyEq (heq x hx)) hi hinf'

end GiantVortex.RadialOrigin
end
