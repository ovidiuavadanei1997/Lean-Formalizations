module

public import GiantVortex.HalfLineMapAffine
public import GiantVortex.PairNormInclusion

/-! Literal Green maps commute with a coordinate-preserving change of weight. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

private local instance {K : ℝ} {w dw : C(Ici K,ℝ)} :
    NormedSpace ℝ (WithLp 1 (HalfLineC1.Jet K w dw × HalfLineC1.Jet K w dw)) :=
  WithLp.instProdNormedSpace 1 ℝ _ _

set_option backward.isDefEq.respectTransparency false in
theorem halfLine_maps_commute_with_reweighting {K β : ℝ} {w dw v dv : C(Ici K,ℝ)}
    (hv : ∀ x, v x ≠ 0) (hdv : ∀ x, dv x ≠ 0)
    (d : ℝ → ℝ) (G : C(Ici K,ℝ))
    (I : HalfLineC1.Jet K w dw →L[ℝ] HalfLineC1.Jet K v dv)
    (hI : ∀ z x, HalfLineC1.value (I z) x = HalfLineC1.value z x) :
    let E := HalfLineC1.Jet K w dw
    let F := HalfLineC1.Jet K v dv
    let S := WithLp 1 (E × E)
    let T := WithLp 1 (F × F)
    ∀ J : S →L[ℝ] T, (∀ z, (J z).fst = I z.fst ∧ (J z).snd = I z.snd) →
    ∀ P : ℝ × S → S, ∀ Q : ℝ × T → T,
      (∀ C z x,
        HalfLineC1.value (P (C,z)).fst x = C*d x+
          ScalarHalfLine.response d (companion d K)
            (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
        HalfLineC1.value (P (C,z)).snd x = ∫ s in Ici (x:ℝ), (s-x)*
          HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) s) →
      (∀ C z x,
        HalfLineC1.value (Q (C,z)).fst x = C*d x+
          ScalarHalfLine.response d (companion d K)
            (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
        HalfLineC1.value (Q (C,z)).snd x = ∫ s in Ici (x:ℝ), (s-x)*
          HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) s) →
      ∀ C z, Q (C,J z) = J (P (C,z)) := by
  intro E F S T J hJ P Q hP hQ C z
  have hfst : ∀ z : S, HalfLineC1.value (J z).fst = HalfLineC1.value z.fst := by
    intro z
    rw [(hJ z).1]
    exact ContinuousMap.ext (hI z.fst)
  have hsnd : ∀ z : S, HalfLineC1.value (J z).snd = HalfLineC1.value z.snd := by
    intro z
    rw [(hJ z).2]
    exact ContinuousMap.ext (hI z.snd)
  apply (WithLp.ext_iff 1).mpr
  apply Prod.ext
  · apply HalfLineC1.ext_value hv hdv
    intro x
    change HalfLineC1.value (Q (C,J z)).fst x = HalfLineC1.value (J (P (C,z))).fst x
    rw [hfst,(hP C z x).1,(hQ C (J z) x).1,hfst,hsnd]
  · apply HalfLineC1.ext_value hv hdv
    intro x
    change HalfLineC1.value (Q (C,J z)).snd x = HalfLineC1.value (J (P (C,z))).snd x
    rw [hsnd,(hP C z x).2,(hQ C (J z) x).2,hfst,hsnd]

end GiantVortex.NonlinearLeft
end
