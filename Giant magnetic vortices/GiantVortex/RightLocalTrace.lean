module

public import GiantVortex.RightControlCanonical
import GiantVortex.ExteriorBesselPolynomialSources
import Mathlib.Tactic.NormNum

/-! Local traces come from fixed points on the amplitude disk in the common
closed ball. Decay follows from membership in the weighted space. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

private theorem decays_of_scaled {q C : ℝ} (hq : 0 < q)
    (f : Ici (K:ℝ) → ℝ) (hf : ∀ t : Ici (K:ℝ), |Real.exp (q*(t:ℝ)) * f t| ≤ C) :
    Tendsto f atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-q*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))
  have hl := ((tendsto_comp_val_Ici_atTop (a := (K:ℝ)) |>.mpr he)).mul_const C
  rw [zero_mul] at hl
  apply squeeze_zero_norm (fun t => ?_) hl
  have h := mul_le_mul_of_nonneg_left (hf t) (Real.exp_pos (-q*(t:ℝ))).le
  rw [abs_mul,Real.abs_exp,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul] at h
  simpa only [Real.norm_eq_abs, neg_mul] using h

theorem weighted_tail_decays (u : ExteriorC2Space β K) :
    Tendsto (fun y => fieldG u 0 y) atTop (𝓝 0) ∧ Tendsto (fun y => fieldH u 0 y) atTop (𝓝 0) :=
  ⟨decays_of_scaled (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)) _
      (fun t => (ExteriorPolynomial.scaled_fields_le_norm u 0 t).1),
    decays_of_scaled (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 2) β.property.1)) _
      (fun t => (ExteriorPolynomial.scaled_fields_le_norm u 0 t).2)⟩

theorem local_trace_set {r : Option ℝ} {a : ℝ × ℝ} {b : ℝ}
    {T : ℝ × ℝ → ExteriorC2Space β K} (hb : 0 < b) (ht : chartOn β K r a b T) :
    traceMap T '' disk =
      {x | ∃ z ∈ disk, ∃ v : ExteriorC2Space β K, ‖v‖ ≤ b ∧ volterra r (a+z) v v ∧
        Tendsto (fun y => fieldG v 0 y) atTop (𝓝 0) ∧
        Tendsto (fun y => fieldH v 0 y) atTop (𝓝 0) ∧ x = cauchyTrace v} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hv,he,_⟩ := ht.2.2 z hz
    obtain ⟨hg,hh⟩ := weighted_tail_decays (T z)
    exact ⟨z,hz,T z,hv.trans (half_le_self hb.le),he,hg,hh,rfl⟩
  · rintro ⟨z,hz,v,hv,he,_,_,rfl⟩
    exact ⟨z,hz,congrArg cauchyTrace ((ht.2.2 z hz).2.2 v hv he).symm⟩

end GiantVortex.RightTail
end
