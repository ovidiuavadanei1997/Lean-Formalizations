module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A finite-interval FTC that does not prescribe the function's point value at zero. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem integral_zero_to_of_hasDerivAt {f d : ℝ → ℝ} {u c : ℝ}
    (hu : 0 < u) (hd : ∀ x ∈ Ioc 0 u, HasDerivAt f (d x) x)
    (hi : IntervalIntegrable d volume 0 u) (h0 : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    (∫ x in (0 : ℝ)..u, d x) = f u - c := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu
    (fun x hx => hd x ⟨hx.1, hx.2.le⟩) hi h0
    ((hd u ⟨hu, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end GiantVortex.RadialOrigin
end
