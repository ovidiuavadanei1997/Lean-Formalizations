module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A continuous reciprocal coefficient on an expanding radial domain.
The clamp is auxiliary; above -R/2 this is exactly 1/(R+y). -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ProfileCompactness

theorem continuous_clamped_reciprocal {R : ℝ} (hR : 0 < R) :
    Continuous (fun y : ℝ => (R + max y (-R / 2))⁻¹) := by
  apply (continuous_const.add (continuous_id.max continuous_const)).inv₀
  intro y
  have hmax := le_max_right y (-R / 2)
  exact ne_of_gt (by linarith only [hR,hmax] : 0 < R + max y (-R / 2))

theorem tendstoUniformly_clamped_reciprocal
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hRinf : Tendsto R atTop atTop) :
    TendstoUniformly (fun j (y : ℝ) => (R j + max y (-R j / 2))⁻¹)
      (fun _ => (0 : ℝ)) atTop := by
  have hbound (j : ℕ) (y : ℝ) : |(R j + max y (-R j / 2))⁻¹| ≤ 2 / R j := by
    have hmax := le_max_right y (-R j / 2)
    have hden : 0 < R j + max y (-R j / 2) := by linarith only [hR j,hmax]
    rw [abs_of_pos (inv_pos.mpr hden)]
    calc
      (R j + max y (-R j / 2))⁻¹ ≤ (R j / 2)⁻¹ :=
        inv_anti₀ (half_pos (hR j)) (by linarith only [hmax])
      _ = 2 / R j := by field_simp [(hR j).ne']
  have hlim : Tendsto (fun j => 2 / R j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hRinf).const_mul (2 : ℝ)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
  intro y
  simpa only [Real.dist_eq,zero_sub,abs_neg] using (hbound j y).trans_lt hj

end GiantVortex.ProfileCompactness
end
