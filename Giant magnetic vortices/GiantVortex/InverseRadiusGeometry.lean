module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Positivity

/-! The inverse-radius coordinate carries a punctured finite interval to a closed negative ray. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.InverseRadius

@[expose] noncomputable def coordinate (x : ℝ) : ℝ := -x⁻¹

theorem coordinate_involutive (x : ℝ) : coordinate (coordinate x) = x := by
  simp only [coordinate, inv_neg, inv_inv, neg_neg]

theorem coordinate_pos {x : ℝ} (hx : x < 0) : 0 < coordinate x :=
  neg_pos.mpr (inv_lt_zero.mpr hx)

theorem coordinate_mapsTo {L : ℝ} (hL : 0 < L) :
    MapsTo coordinate (Iic (-L⁻¹)) (Ioc 0 L) := by
  intro x hx
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos (inv_pos.mpr hL))
  refine ⟨coordinate_pos hxneg, ?_⟩
  change -x⁻¹ ≤ L
  rw [← inv_neg]
  exact (inv_le_comm₀ (neg_pos.mpr hxneg) hL).mpr (by simpa only [neg_neg] using neg_le_neg hx)

theorem coordinate_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt coordinate ((coordinate x) ^ 2) x := by
  change HasDerivAt (fun t : ℝ => -t⁻¹) ((-x⁻¹) ^ 2) x
  simpa only [Pi.neg_def, neg_neg, neg_sq, inv_pow] using (hasDerivAt_inv hx).neg

theorem coordinate_tendsto : Tendsto coordinate atBot (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun x : ℝ => -x⁻¹) atBot (𝓝 0)
    simpa only [neg_zero] using (tendsto_inv_atBot_zero (𝕜 := ℝ)).neg
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact coordinate_pos hx

end GiantVortex.InverseRadius
end
