module

public import GiantVortex.ScalarHalfLineGreenCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Parameter continuity of the literal half-line Green formulas, via a fixed
improper integral and finite primitives. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex

set_option backward.isDefEq.respectTransparency false in
theorem continuous_joint_tail_integral {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {K : ℝ} (F : A → ℝ → ℝ)
    (hF : Continuous (fun t : A × ℝ => F t.1 t.2))
    (b : ℝ → ℝ) (hb : IntegrableOn b (Ici K))
    (hbound : ∀ a x, K ≤ x → |F a x| ≤ b x) :
    Continuous (fun t : A × Ici K => ∫ x in Ici (t.2:ℝ), F t.1 x) := by
  have hi : ∀ a, IntegrableOn (F a) (Ici K) := by
    intro a
    exact hb.mono' ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ici (fun x hx =>
        (Real.norm_eq_abs _).trans_le (hbound a x hx)))
  have htotal : Continuous (fun a => ∫ x in Ici K, F a x) :=
    continuous_of_dominated
      (fun a => ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict))
      (fun a => ae_restrict_of_forall_mem measurableSet_Ici (fun x hx =>
        (Real.norm_eq_abs _).trans_le (hbound a x hx))) hb
      (Filter.Eventually.of_forall (fun x => hF.comp (continuous_id.prodMk continuous_const)))
  have hfinite : Continuous (fun t : A × ℝ => ∫ x in K..t.2, F t.1 x) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hF
  have hc : Continuous (fun t : A × Ici K =>
      (∫ x in Ici K, F t.1 x)-(∫ x in K..(t.2:ℝ), F t.1 x)) :=
    (htotal.comp continuous_fst).sub
    (hfinite.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  apply hc.congr
  intro t
  have hh := intervalIntegral.integral_Ici_sub_Ici' (hi t.1)
    ((hi t.1).mono_set (Ici_subset_Ici.mpr t.2.property))
  linarith only [hh]

set_option backward.isDefEq.respectTransparency false in
theorem continuous_joint_companion {A : Type*} [TopologicalSpace A]
    (d dp : A → ℝ → ℝ) (K : ℝ)
    (hd : Continuous (fun t : A × ℝ => d t.1 t.2))
    (hdp : Continuous (fun t : A × ℝ => dp t.1 t.2))
    (hne : ∀ a x, d a x ≠ 0) :
    Continuous (fun t : A × ℝ => ScalarReductionOfOrder.companion (d t.1) K t.2) ∧
    Continuous (fun t : A × ℝ => ScalarReductionOfOrder.companionJet (d t.1) (dp t.1) K t.2) := by
  have hinv : Continuous (fun t : A × ℝ => (d t.1 t.2^2)⁻¹) :=
    (hd.pow 2).inv₀ (fun t => pow_ne_zero 2 (hne t.1 t.2))
  have hprim : Continuous (fun t : A × ℝ => ∫ x in K..t.2, (d t.1 x^2)⁻¹) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (a : A) (x : ℝ) => (d a x^2)⁻¹) (μ := volume) (a₀ := K) hinv
  exact ⟨hd.mul hprim,(hdp.mul hprim).add (hd.inv₀ (fun t => hne t.1 t.2))⟩

set_option backward.isDefEq.respectTransparency false in
theorem continuous_joint_scalar_response {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {K : ℝ} (d dp ell ellp F : A → ℝ → ℝ)
    (hd : Continuous (fun t : A × ℝ => d t.1 t.2))
    (hdp : Continuous (fun t : A × ℝ => dp t.1 t.2))
    (hl : Continuous (fun t : A × ℝ => ell t.1 t.2))
    (hlp : Continuous (fun t : A × ℝ => ellp t.1 t.2))
    (hF : Continuous (fun t : A × ℝ => F t.1 t.2))
    (b : ℝ → ℝ) (hb : IntegrableOn b (Ici K))
    (hbound : ∀ a x, K ≤ x → |d a x*F a x| ≤ b x) :
    Continuous (fun t : A × Ici K => ScalarHalfLine.response (d t.1) (ell t.1) (F t.1) K t.2) ∧
    Continuous (fun t : A × Ici K => ScalarHalfLine.responseJet
      (d t.1) (dp t.1) (ell t.1) (ellp t.1) (F t.1) K t.2) := by
  have htail := continuous_joint_tail_integral (fun a x => d a x*F a x) (hd.mul hF) b hb hbound
  have hprim : Continuous (fun t : A × ℝ => ∫ x in K..t.2, ell t.1 x*F t.1 x) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (a : A) (x : ℝ) => ell a x*F a x) (μ := volume) (a₀ := K) (hl.mul hF)
  have hr : Continuous (fun t : A × Ici K => (t.1,(t.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ⟨((hd.comp hr).neg.mul (hprim.comp hr)).sub ((hl.comp hr).mul htail),
    ((hdp.comp hr).neg.mul (hprim.comp hr)).sub ((hlp.comp hr).mul htail)⟩

set_option backward.isDefEq.respectTransparency false in
theorem continuous_joint_magnetic_response {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {K : ℝ} (F : A → ℝ → ℝ)
    (hF : Continuous (fun t : A × ℝ => F t.1 t.2))
    (b : ℝ → ℝ) (hb : IntegrableOn b (Ici K))
    (hmb : IntegrableOn (fun x => |x| * b x) (Ici K))
    (hbound : ∀ a x, K ≤ x → |F a x| ≤ b x) :
    Continuous (fun t : A × Ici K => ∫ x in Ici (t.2:ℝ), (x-t.2)*F t.1 x) ∧
    Continuous (fun t : A × Ici K => -(∫ x in Ici (t.2:ℝ), F t.1 x)) := by
  have hM : Continuous (fun t : A × ℝ => t.2*F t.1 t.2) := continuous_snd.mul hF
  have hboundM : ∀ a x, K ≤ x → |x*F a x| ≤ |x| * b x := by
    intro a x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound a x hx) (abs_nonneg x)
  have ht := continuous_joint_tail_integral F hF b hb hbound
  have hm := continuous_joint_tail_integral (fun a x => x*F a x) hM (fun x => |x| * b x) hmb hboundM
  have hi : ∀ a, IntegrableOn (F a) (Ici K) := fun a =>
    hb.mono' ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ici (fun x hx =>
        (Real.norm_eq_abs _).trans_le (hbound a x hx)))
  have hmi : ∀ a, IntegrableOn (fun x => x*F a x) (Ici K) := fun a =>
    hmb.mono' ((hM.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ici (fun x hx =>
        (Real.norm_eq_abs _).trans_le (hboundM a x hx)))
  refine ⟨?_,ht.neg⟩
  exact (hm.sub ((continuous_subtype_val.comp continuous_snd).mul ht)).congr
    (fun t => (MagneticHalfLine.green_eq_moments (hi t.1) (hmi t.1) t.2.property).symm)

end GiantVortex
end
