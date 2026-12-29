module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.NhdsWithin
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.GroupWithZero

/-! Ordinary endpoint and sign transport under positive dilation. This file
does not assert an admissible-class or energy-minimum characterization. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.RadialScalingOrdinary

/-- Positive division maps the actual right-hand zero filter to itself. -/
theorem tendsto_div_const_nhdsGT_zero_of_pos (t : ℝ) (ht : 0 < t) :
    Tendsto (fun r : ℝ => r / t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_div] using hid.div_const t
  · exact (eventually_mem_nhdsWithin :
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioi 0).mono
        (fun r hr => div_pos hr ht)

/-- Both source endpoint limits and positive-ray nonnegativity survive positive dilation. -/
theorem positive_dilation_endpoints_and_nonneg
    (f : ℝ → ℝ) (t L0 Linf : ℝ) (ht : 0 < t)
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L0))
    (hinf : Tendsto f atTop (𝓝 Linf))
    (hnonneg : ∀ r : ℝ, 0 < r → 0 ≤ f r) :
    Tendsto (fun r : ℝ => f (r / t)) (𝓝[>] (0 : ℝ)) (𝓝 L0) ∧
      Tendsto (fun r : ℝ => f (r / t)) atTop (𝓝 Linf) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ f (r / t)) := by
  have htop : Tendsto (fun r : ℝ => r / t) atTop atTop :=
    Tendsto.atTop_div_const ht tendsto_id
  refine ⟨hzero.comp (tendsto_div_const_nhdsGT_zero_of_pos t ht), hinf.comp htop, ?_⟩
  intro r hr
  exact hnonneg (r / t) (div_pos hr ht)

end GiantVortex.RadialScalingOrdinary

end
