module

public import GiantVortex.LeftlineODEVelocityContinuityV1
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Joint velocity continuity on a right ray from actual first and second jets.
Reflection reduces to the existing finite-interval recovery identity. -/

public section
open Set
namespace GiantVortex.RightRayODEVelocityContinuity
open WeberActualModelKernel

theorem velocity_family_joint_continuous {A : Type*} [TopologicalSpace A] {L : ℝ}
    (u v f : A → ℝ → ℝ)
    (hu : Continuous (fun z : A × Ici L => u z.1 z.2))
    (hf : Continuous (fun z : A × Ici L => f z.1 z.2))
    (hup : ∀ a x, x ∈ Ici L → HasDerivWithinAt (u a) (v a x) (Ici L) x)
    (hvp : ∀ a x, x ∈ Ici L → HasDerivWithinAt (v a) (f a x) (Ici L) x) :
    Continuous (fun z : A × Ici L => v z.1 z.2) := by
  have hm : MapsTo (fun x : ℝ => -x) (Iic (-L)) (Ici L) :=
    fun x hx => by simpa only [mem_Ici, neg_neg] using neg_le_neg hx
  have hj (g gp : ℝ → ℝ)
      (hg : ∀ x ∈ Ici L, HasDerivWithinAt g (gp x) (Ici L) x) :
      ∀ y ∈ Iic (-L), HasDerivWithinAt (fun t => g (-t)) (-gp (-y)) (Iic (-L)) y :=
    fun y hy => by
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
        (hg (-y) (hm hy)).comp y (hasDerivWithinAt_id y (Iic (-L))).neg hm
  have hr : Continuous (fun z : A × Iic (-L) => (z.1, (⟨-(z.2 : ℝ), hm z.2.property⟩ : Ici L))) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)
  let ur : A → C(Iic (-L), ℝ) := fun a => ⟨fun y => u a (-(y : ℝ)),
    (hu.comp hr).comp (continuous_const.prodMk continuous_id)⟩
  let vr : A → C(Iic (-L), ℝ) := fun a => ⟨fun y => -v a (-(y : ℝ)),
    ((show ContinuousOn (v a) (Ici L) from fun y hy => (hvp a y hy).continuousWithinAt).comp_continuous
      continuous_subtype_val.neg (fun y => hm y.property)).neg⟩
  let fr : A → C(Iic (-L), ℝ) := fun a => ⟨fun y => f a (-(y : ℝ)),
    (hf.comp hr).comp (continuous_const.prodMk continuous_id)⟩
  have hc := LeftlineODEVelocityContinuityV1.velocity_family_joint_continuous ur vr fr
    (hu.comp hr) (hf.comp hr)
    (fun a x => (hj (u a) (v a) (hup a) x x.property).congr_of_mem
      (fun y hy => by rw [clamp_apply (ur a) hy]; rfl) x.property)
    (fun a x => ((hj (v a) (f a) (hvp a) x x.property).fun_neg.congr_deriv
      (neg_neg _)).congr_of_mem
      (fun y hy => by rw [clamp_apply (vr a) hy]; rfl) x.property)
  have hback : Continuous (fun z : A × Ici L =>
      (z.1, (⟨-(z.2 : ℝ), neg_le_neg z.2.property⟩ : Iic (-L)))) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)
  exact (hc.neg.comp hback).congr
        (fun z => by change -(-v z.1 (-(-(z.2 : ℝ)))) = v z.1 z.2; rw [neg_neg, neg_neg])

end GiantVortex.RightRayODEVelocityContinuity
end
