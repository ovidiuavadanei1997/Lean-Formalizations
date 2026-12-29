module

public import GiantVortex.LeftlineScalarVelocityZeroLimitV1
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Right-ray velocity decay from actual position and second-forcing decay.
No derivative of an asymptotic formula is taken. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightRayScalarVelocityZeroLimit
open WeberActualModelKernel

theorem velocity_tendsto_zero_of_position_and_forcing {L : ℝ} (u v f : ℝ → ℝ)
    (hu : ∀ x ∈ Ici L, HasDerivWithinAt u (v x) (Ici L) x)
    (hv : ∀ x ∈ Ici L, HasDerivWithinAt v (f x) (Ici L) x)
    (hf : ContinuousOn f (Ici L))
    (hu0 : Tendsto u atTop (𝓝 0)) (hf0 : Tendsto f atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  have hm : MapsTo (fun x : ℝ => -x) (Iic (-L)) (Ici L) :=
    fun x hx => by simpa only [mem_Ici, neg_neg] using neg_le_neg hx
  have hj (g gp : ℝ → ℝ)
      (hg : ∀ x ∈ Ici L, HasDerivWithinAt g (gp x) (Ici L) x) :
      ∀ y ∈ Iic (-L), HasDerivWithinAt (fun t => g (-t)) (-gp (-y)) (Iic (-L)) y :=
    fun y hy => by
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
        (hg (-y) (hm hy)).comp y (hasDerivWithinAt_id y (Iic (-L))).neg hm
  let ur : C(Iic (-L), ℝ) := ⟨fun y => u (-(y : ℝ)),
    (show ContinuousOn u (Ici L) from fun x hx => (hu x hx).continuousWithinAt).comp_continuous
      continuous_subtype_val.neg (fun y => hm y.property)⟩
  let vr : C(Iic (-L), ℝ) := ⟨fun y => -v (-(y : ℝ)),
    ((show ContinuousOn v (Ici L) from fun x hx => (hv x hx).continuousWithinAt).comp_continuous
      continuous_subtype_val.neg (fun y => hm y.property)).neg⟩
  let fr : C(Iic (-L), ℝ) := ⟨fun y => f (-(y : ℝ)),
    hf.comp_continuous continuous_subtype_val.neg (fun y => hm y.property)⟩
  have hur : Tendsto (clamp ur) atBot (𝓝 0) :=
    (hu0.comp tendsto_neg_atBot_atTop).congr' ((eventually_le_atBot (-L)).mono
      (fun y hy => by rw [clamp_apply ur hy]; rfl))
  have hfr : Tendsto (clamp fr) atBot (𝓝 0) :=
    (hf0.comp tendsto_neg_atBot_atTop).congr' ((eventually_le_atBot (-L)).mono
      (fun y hy => by rw [clamp_apply fr hy]; rfl))
  have hvr := LeftlineScalarVelocityZeroLimitV1.velocity_tendsto_zero_of_position_and_forcing ur vr fr
    (fun x => (hj u v hu x x.property).congr_of_mem
      (fun y hy => by rw [clamp_apply ur hy]; rfl) x.property)
    (fun x => ((hj v f hv x x.property).fun_neg.congr_deriv (neg_neg _)).congr_of_mem
      (fun y hy => by rw [clamp_apply vr hy]; rfl) x.property) hur hfr
  have ht : Tendsto (fun y => -v (-y)) atBot (𝓝 0) :=
    hvr.congr' ((eventually_le_atBot (-L)).mono (fun y hy => by rw [clamp_apply vr hy]; rfl))
  simpa only [Function.comp_def, neg_neg, neg_zero] using (ht.comp tendsto_neg_atTop_atBot).neg

end GiantVortex.RightRayScalarVelocityZeroLimit
end
