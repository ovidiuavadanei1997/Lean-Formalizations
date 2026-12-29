module

public import GiantVortex.NonlinearLeftBallBounds

/-! The literal half-line map is affine in the boundary amplitude. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem halfLine_map_affine {K β : ℝ} {w dw : C(Ici K,ℝ)}
    (hw : ∀ x, w x ≠ 0) (hdw : ∀ x, dw x ≠ 0)
    (G : C(Ici K,ℝ)) (d : ℝ → ℝ) (v : HalfLineC1.Jet K w dw)
    (hv : ∀ x, HalfLineC1.value v x = d x) :
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    ∀ P : ℝ × State → State,
      (∀ C z x,
        HalfLineC1.value (P (C,z)).fst x = C*d x +
          ScalarHalfLine.response d (companion d K)
            (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
        HalfLineC1.value (P (C,z)).snd x = ∫ s in Ici (x:ℝ), (s-x)*
          HalfLineC1.extend (magneticSourceMap G (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) s) →
      ∀ C z, P (C,z) = C • WithLp.toLp 1 (v,(0:E))+P (0,z) := by
  intro E State P hP C z
  apply (WithLp.ext_iff 1).mpr
  apply Prod.ext
  · apply HalfLineC1.ext_value hw hdw
    intro x
    change HalfLineC1.value (P (C,z)).fst x = HalfLineC1.value (C • v+(P (0,z)).fst) x
    rw [HalfLineC1.value_add,ContinuousMap.add_apply,HalfLineC1.value_smul,
      ContinuousMap.smul_apply,smul_eq_mul,hv,(hP C z x).1,(hP 0 z x).1,zero_mul,zero_add]
  · apply HalfLineC1.ext_value hw hdw
    intro x
    change HalfLineC1.value (P (C,z)).snd x = HalfLineC1.value (C • (0:E)+(P (0,z)).snd) x
    rw [smul_zero,zero_add]
    exact (hP C z x).2.trans (hP 0 z x).2.symm

end GiantVortex.NonlinearLeft
end
