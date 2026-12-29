module

public import GiantVortex.HalfLineWeightedJetBasic

/-! Norm-continuous genuine jets have jointly continuous physical coordinates. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

set_option backward.isDefEq.respectTransparency false in
theorem continuous_joint_value {A : Type*} [TopologicalSpace A] {K : ℝ}
    {w dw : C(Ici K,ℝ)} (z : A → Jet K w dw) (hz : Continuous z) :
    Continuous (fun t : A × Ici K => value (z t.1) t.2) := by
  have h0 : Continuous (fun a => (z a).val.fst) :=
    (WithLp.continuous_fst 1 _ _).comp (continuous_subtype_val.comp hz)
  exact (w.continuous.comp continuous_snd).mul
    (continuous_eval.comp ((h0.comp continuous_fst).prodMk continuous_snd))

set_option backward.isDefEq.respectTransparency false in
theorem continuous_joint_velocity {A : Type*} [TopologicalSpace A] {K : ℝ}
    {w dw : C(Ici K,ℝ)} (z : A → Jet K w dw) (hz : Continuous z) :
    Continuous (fun t : A × Ici K => velocity (z t.1) t.2) := by
  have h1 : Continuous (fun a => (z a).val.snd) :=
    (WithLp.continuous_snd 1 _ _).comp (continuous_subtype_val.comp hz)
  exact (dw.continuous.comp continuous_snd).mul
    (continuous_eval.comp ((h1.comp continuous_fst).prodMk continuous_snd))

end GiantVortex.HalfLineC1
end
