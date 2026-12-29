module

public import GiantVortex.RightControlProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The two physical variations recover the scaled coefficient errors
without an exponential loss. This uses order zero at the closed endpoint. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

theorem variation_sub (u v : ExteriorC2Space β K) (y : Ici (K:ℝ)) :
    variationState (u-v) y = variationState u y - variationState v y := by
  funext i
  fin_cases i
  · change -fieldH (u-v) 0 y = -fieldH u 0 y - -fieldH v 0 y
    rw [(exterior_fields_sub _ _ _ _).2,neg_sub,neg_sub_neg]
  · exact (exterior_fields_sub u v 0 y).1
  · change -fieldH (u-v) 1 y = -fieldH u 1 y - -fieldH v 1 y
    rw [(exterior_fields_sub _ _ _ _).2,neg_sub,neg_sub_neg]
  · exact (exterior_fields_sub u v 1 y).1

theorem scaled_error_bound {T : ℝ × ℝ → ExteriorC2Space β K} {z : ℝ × ℝ}
    (ht : ContDiffOn ℝ 2 T disk) (hz : z ∈ disk)
    {L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K} (hl : basis none L)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ h : ℝ × ℝ, ‖d1 T z h - L h‖ ≤ δ * ‖h‖) :
    ‖scaledDerivative T z - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro h
  have hw := (scaled_state_bound (d1 T z h - L h)).trans (he h)
  rw [variation_sub,map_sub,scaled_modes hl] at hw
  change ‖scaledProjection β K (fderiv ℝ (fun x => cauchyTrace (T x)) z h) - h‖ ≤ _
  rw [derivative_trace ht hz h]
  exact hw

theorem scaled_fderiv {T : ℝ × ℝ → ExteriorC2Space β K} {z : ℝ × ℝ}
    (ht : ContDiffOn ℝ 2 (traceMap T) disk) (hz : z ∈ disk) :
    fderiv ℝ (fun t => scaledProjection β K (traceMap T t)) z = scaledDerivative T z :=
  ((scaledProjection β K).hasFDerivAt.comp z
    ((ht.contDiffAt (disk_open.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt).fderiv

end GiantVortex.RightTail
end
