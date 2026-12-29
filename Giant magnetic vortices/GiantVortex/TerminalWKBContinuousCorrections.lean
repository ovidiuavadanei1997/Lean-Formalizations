module

public import GiantVortex.TerminalWKBShiftedKernel
public import GiantVortex.TerminalWKBShiftedMass
public import GiantVortex.LeftlineCausalOperatorContinuityV1
public import GiantVortex.LeftlineAffineFixedPointParameterContinuityV1

/-! A continuous parameter family of actual terminal-Volterra fixed points
on the common right ray, from the explicit cubic defect majorant. -/

public section
open Set Real MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.TerminalWKB

theorem exists_continuous_shifted_corrections {A : Type*} [MetricSpace A]
    (p E : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hp0 : ∀ a x, 0 < p a x) (hE : Continuous (fun z : A × ℝ => E z.1 z.2))
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hb : ∀ a s, L ≤ s → |E a s| / p a s ≤ C / s ^ 3)
    (hsmall : C / (4 * L ^ 2) ≤ 1 / 2) :
    ∃ v : A → (Ici L →ᵇ ℝ), Continuous v ∧ ∀ (a : A) (y : Ici L),
      v a y = 1 + ∫ t : ℝ in Ici 0, shiftedKernel (p a) (E a) L y (projIci 0 t) *
        v a (projIci L (L + t)) := by
  exact
    let K := fun a => shiftedKernel (p a) (E a) L
    let w := fun t : ℝ => (C / 2) / (L + t) ^ 3
    let hK := shiftedKernel_joint_continuous p E hp (fun a x => (hp0 a x).ne') hE L
    let hw := shifted_cubic_integrableOn C hL
    let hBound : ∀ (a : A) (y : Ici L) (t : Ici (0 : ℝ)), |K a y t| ≤ w t :=
      fun a y t => abs_shiftedKernel_le_cube y t (hp0 a (L + t))
        (hb a (L + t) (le_add_of_nonneg_right t.property))
    let hCausal : ∀ (a : A) (y : Ici L) (t : Ici (0 : ℝ)),
        (t : ℝ) ≤ (y : ℝ) - L → K a y t = 0 :=
      fun a y t ht => shiftedKernel_eq_zero
        (hp.comp (continuous_const.prodMk continuous_id)) (fun x => (hp0 a x).le) y t ht
    let T := CausalOperatorContinuity.causalOperator K hK w hw hBound
    let hT := CausalOperatorContinuity.continuous_causalOperator K hK w hw hBound hCausal
    let hn : ∀ a : A, ‖T a‖ ≤ (1 / 2 : ℝ) := fun a =>
      ((CausalOperatorContinuity.norm_causalOperator_le K hK w hw hBound a).trans_eq
        (integral_abs_shifted_cubic hC hL)).trans hsmall
    (AffineFixedPointParameterContinuity.existsUnique_continuous_affine_fixedPoints
      T hT hn (fun _ : A => (1 : Ici L →ᵇ ℝ)) continuous_const).exists.elim
      (fun v hv => ⟨v, hv.2, fun a y => congrArg (fun F : Ici L →ᵇ ℝ => F y) (hv.1 a)⟩)

end GiantVortex.TerminalWKB
end
