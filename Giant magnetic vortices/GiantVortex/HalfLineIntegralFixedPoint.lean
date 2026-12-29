module

public import GiantVortex.SumNormBallContraction
public import GiantVortex.HalfLineWeightedJetComplete
public import GiantVortex.HalfLineWeightedJetAlgebra
public import GiantVortex.ScalarHalfLineGreenCalculus

/-! Original-ball fixed points for the literal noncompact Green equations. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open HalfLineC1 ScalarReductionOfOrder

theorem existsUnique_halfLine_integral_fixedPoint {K C r : ℝ}
    {w dw : C(Ici K, ℝ)} (hw : ∀ x, w x ≠ 0) (hdw : ∀ x, dw x ≠ 0)
    (hr : 0 ≤ r) (d : ℝ → ℝ) (Fs Fm : Jet K w dw → Jet K w dw → ℝ → ℝ)
    (v : Jet K w dw) (hv : ∀ x, value v x = d x)
    (hresp : ∀ φ h : Jet K w dw, ∃! z : Jet K w dw × Jet K w dw,
      ∀ x : Ici K, value z.1 x = ScalarHalfLine.response d (companion d K) (Fs φ h) K x ∧
        value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm φ h s)
    (hball : ∀ φ h : Jet K w dw, ∀ z : Jet K w dw × Jet K w dw,
      ‖φ‖+‖h‖ ≤ r →
      (∀ x : Ici K, value z.1 x = ScalarHalfLine.response d (companion d K) (Fs φ h) K x ∧
        value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm φ h s) → ‖C • v+z.1‖+‖z.2‖ ≤ r)
    (hLip : ∀ φ h ψ k : Jet K w dw, ∀ z u : Jet K w dw × Jet K w dw,
      ‖φ‖+‖h‖ ≤ r → ‖ψ‖+‖k‖ ≤ r →
      (∀ x : Ici K, value z.1 x = ScalarHalfLine.response d (companion d K) (Fs φ h) K x ∧
        value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm φ h s) →
      (∀ x : Ici K, value u.1 x = ScalarHalfLine.response d (companion d K) (Fs ψ k) K x ∧
        value u.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm ψ k s) →
      ‖(C • v+z.1)-(C • v+u.1)‖+‖z.2-u.2‖ ≤ (1/3:ℝ)*(‖φ-ψ‖+‖h-k‖)) :
    ∃! z : Jet K w dw × Jet K w dw, ‖z.1‖+‖z.2‖ ≤ r ∧
      ∀ x : Ici K,
        value z.1 x = C*d x+ScalarHalfLine.response d (companion d K) (Fs z.1 z.2) K x ∧
        value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm z.1 z.2 s := by
  choose R hR using fun φ h => (hresp φ h).exists
  let P : Jet K w dw × Jet K w dw → Jet K w dw × Jet K w dw :=
    fun z => (C • v+(R z.1 z.2).1, (R z.1 z.2).2)
  have hP : ∀ z x, value (P z).1 x =
      C*d x+ScalarHalfLine.response d (companion d K) (Fs z.1 z.2) K x ∧
      value (P z).2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm z.1 z.2 s := by
    intro z x
    refine ⟨?_, (hR z.1 z.2 x).2⟩
    change value (C • v+(R z.1 z.2).1) x = _
    rw [value_add, value_smul]
    exact congrArg₂ (fun a b:ℝ => a+b) (congrArg (C*·) (hv x)) (hR z.1 z.2 x).1
  have hiff : ∀ z, P z = z ↔ ∀ x : Ici K,
      value z.1 x = C*d x+ScalarHalfLine.response d (companion d K) (Fs z.1 z.2) K x ∧
      value z.2 x = ∫ s in Ici (x:ℝ), (s-x)*Fm z.1 z.2 s := by
    intro z
    exact ⟨fun hz x => ⟨
      (congrArg (fun u => value u.1 x) hz).symm.trans (hP z x).1,
      (congrArg (fun u => value u.2 x) hz).symm.trans (hP z x).2⟩, fun hz => Prod.ext
      (ext_value hw hdw (fun x => (hP z x).1.trans (hz x).1.symm))
      (ext_value hw hdw (fun x => (hP z x).2.trans (hz x).2.symm))⟩
  obtain ⟨z, hz, huniq⟩ := existsUnique_sum_ball_fixedPoint hr P
    (fun z hz => hball z.1 z.2 _ hz (hR z.1 z.2))
    (fun z u hz hu => hLip z.1 z.2 u.1 u.2 _ _ hz hu (hR z.1 z.2) (hR u.1 u.2))
  exact ⟨z, ⟨hz.1, (hiff z).mp hz.2⟩, fun u hu => huniq u ⟨hu.1, (hiff u).mpr hu.2⟩⟩

end GiantVortex.NonlinearLeft
end
