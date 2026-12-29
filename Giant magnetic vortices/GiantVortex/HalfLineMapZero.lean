module

public import GiantVortex.NonlinearLeftBallBounds

/-! At zero profiles the literal integral map is precisely the homogeneous
scalar mode, with its exact sum norm. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem halfLine_map_zero_norm {K β : ℝ} {w dw : C(Ici K,ℝ)}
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
      ∀ C, ‖P (C,0)‖ = |C| * ‖v‖ := by
  intro E State P hP C
  have heq : P (C,0) = WithLp.toLp 1 (C • v,(0:E)) := by
    apply (WithLp.ext_iff 1).mpr
    apply Prod.ext
    · apply HalfLineC1.ext_value hw hdw
      intro x
      have hs := (halfLine_zero_response (w := w) (dw := dw) β G d (companion d K) x).1
      have h := (hP C 0 x).1
      change HalfLineC1.value (P (C,0)).fst x = C*d x+
        ScalarHalfLine.response d (companion d K)
          (HalfLineC1.extend (scalarSourceMap β G (HalfLineC1.value (0:E)) (HalfLineC1.value (0:E)))) K x at h
      rw [← hs,HalfLineC1.value_zero,ContinuousMap.zero_apply,add_zero] at h
      exact h.trans (by rw [HalfLineC1.value_smul,ContinuousMap.smul_apply,smul_eq_mul,hv])
    · apply HalfLineC1.ext_value hw hdw
      intro x
      exact (hP C 0 x).2.trans
        (halfLine_zero_response (w := w) (dw := dw) β G d (companion d K) x).2.symm
  refine (congrArg norm heq).trans ((WithLp.prod_norm_eq_of_L1 (WithLp.toLp 1 (C • v,(0:E)))).trans ?_)
  change ‖C • v‖+‖(0:E)‖ = |C| * ‖v‖
  rw [halfLine_norm_smul,(show ‖(0:E)‖ = 0 from norm_zero),add_zero]

end GiantVortex.NonlinearLeft
end
