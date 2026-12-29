module

public import GiantVortex.IntervalWeightedJetEquivalence
public import GiantVortex.SmoothContractiveBallFixedPoints

/-! C¹ fixed points on the exact four-supremum ball of finite interval jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

set_option backward.isDefEq.respectTransparency false in
theorem exists_contDiffOn_weighted_fixedPoints {a b r : ℝ} (hab : a ≤ b)
    (w0 w1 : C(Icc a b, ℝ)) (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0)
    (P : ℝ × (Jet a b × Jet a b) → Jet a b × Jet a b)
    (hP : ContDiff ℝ 1 P) {s : Set ℝ} (hr : 0 < r)
    (hzero : ∀ C ∈ s,
      jetNorm w0 w1 h0 h1 (P (C,0)).1 + jetNorm w0 w1 h0 h1 (P (C,0)).2 ≤ r/3)
    (hlip : ∀ C ∈ s, ∀ z u : Jet a b × Jet a b,
      jetNorm w0 w1 h0 h1 z.1 + jetNorm w0 w1 h0 h1 z.2 ≤ r →
      jetNorm w0 w1 h0 h1 u.1 + jetNorm w0 w1 h0 h1 u.2 ≤ r →
      jetNorm w0 w1 h0 h1 ((P (C,z)).1-(P (C,u)).1) +
        jetNorm w0 w1 h0 h1 ((P (C,z)).2-(P (C,u)).2) ≤
      (1/3:ℝ)*(jetNorm w0 w1 h0 h1 (z.1-u.1)+jetNorm w0 w1 h0 h1 (z.2-u.2))) :
    ∃ Z : ℝ → Jet a b × Jet a b, ContDiffOn ℝ 1 Z s ∧ ∀ C ∈ s,
      jetNorm w0 w1 h0 h1 (Z C).1 + jetNorm w0 w1 h0 h1 (Z C).2 ≤ r/2 ∧
      P (C,Z C) = Z C ∧ ∀ u : Jet a b × Jet a b,
        jetNorm w0 w1 h0 h1 u.1 + jetNorm w0 w1 h0 h1 u.2 ≤ r →
        P (C,u) = u → u = Z C := by
  obtain ⟨S,hclosed,e,he⟩ := exists_weighted_jet_equiv hab w0 w1 h0 h1
  let : CompleteSpace S := hclosed.completeSpace_coe
  let F := WithLp 1 (S × S)
  let ep : (Jet a b × Jet a b) ≃L[ℝ] F :=
    (e.prodCongr e).trans (WithLp.prodContinuousLinearEquiv 1 ℝ S S).symm
  have hen : ∀ z, ‖ep z‖ = jetNorm w0 w1 h0 h1 z.1 + jetNorm w0 w1 h0 h1 z.2 :=
    fun z => (WithLp.prod_norm_eq_of_L1 (ep z)).trans (congrArg₂ (fun x y : ℝ => x+y)
      (he z.1) (he z.2))
  let Q : ℝ × F → F := fun t => ep (P (t.1,ep.symm t.2))
  have hQ : ContDiff ℝ 1 Q := ep.contDiff.comp
    (hP.comp (contDiff_fst.prodMk (ep.symm.contDiff.comp contDiff_snd)))
  have hin : ∀ z : F, jetNorm w0 w1 h0 h1 (ep.symm z).1 +
      jetNorm w0 w1 h0 h1 (ep.symm z).2 = ‖z‖ := fun z =>
    (hen (ep.symm z)).symm.trans (congrArg norm (ep.apply_symm_apply z))
  have hQzero : ∀ C ∈ s, ‖Q (C,0)‖ ≤ r/3 := by
    intro C hC
    change ‖ep (P (C,ep.symm 0))‖ ≤ r/3
    rw [map_zero,hen]
    exact hzero C hC
  have hQlip : ∀ C ∈ s, ∀ z u : F, ‖z‖ ≤ r → ‖u‖ ≤ r →
      ‖Q (C,z)-Q (C,u)‖ ≤ (1/3:ℝ)*‖z-u‖ := by
    intro C hC z u hz hu
    change ‖ep (P (C,ep.symm z))-ep (P (C,ep.symm u))‖ ≤ _
    rw [← map_sub,hen]
    exact (hlip C hC _ _ ((hin z).trans_le hz) ((hin u).trans_le hu)).trans_eq
      (congrArg ((1/3:ℝ)*·) (by
        simpa only [map_sub,Prod.fst_sub,Prod.snd_sub] using hin (z-u)))
  obtain ⟨Z,hZs,hZ⟩ := NonlinearLeft.exists_contDiffOn_ball_fixedPoints hQ hr hQzero hQlip
  refine ⟨fun C => ep.symm (Z C),ep.symm.contDiff.comp_contDiffOn hZs,?_⟩
  intro C hC
  refine ⟨(hin (Z C)).trans_le (hZ C hC).1,?_,?_⟩
  · exact ep.injective ((hZ C hC).2.1.trans (ep.apply_symm_apply (Z C)).symm)
  · intro u hu hfix
    apply ep.injective
    rw [ep.apply_symm_apply]
    exact (hZ C hC).2.2 (ep u) ((hen u).trans_le hu)
      (congrArg ep ((congrArg (fun v => P (C,v)) (ep.symm_apply_apply u)).trans hfix))

end GiantVortex.IntervalC1
end
