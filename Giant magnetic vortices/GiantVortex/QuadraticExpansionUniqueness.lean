module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The quadratic coefficient is determined by a quartic remainder. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem quadratic_coefficient_unique {a : ℝ → ℝ} {c d : ℝ}
    (hc : (fun r => a r - (1 + c * r ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (hd : (fun r => a r - (1 + d * r ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    c = d := by
  have hl := ((hc.sub hd).trans_isLittleO
    ((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 4)).mono nhdsWithin_le_nhds)).tendsto_div_nhds_zero
  have heq : (fun r : ℝ => ((a r - (1 + c * r ^ 2)) - (a r - (1 + d * r ^ 2))) / r ^ 2)
      =ᶠ[𝓝[>] 0] (fun _ => d - c) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    field_simp [ne_of_gt hr]
    ring
  have he : (0 : ℝ) = d - c := tendsto_nhds_unique hl (tendsto_const_nhds.congr' heq.symm)
  exact (sub_eq_zero.mp he.symm).symm

end GiantVortex.RadialOrigin
end
