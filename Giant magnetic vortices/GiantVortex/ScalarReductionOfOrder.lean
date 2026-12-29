module

public import GiantVortex.FiniteWeberVolterraFTC
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reduction of order for a nonvanishing scalar solution on a closed interval.
The formulas are literal finite integrals; no endpoint extension is prescribed. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarReductionOfOrder

/-- The reduction-of-order companion based at the left endpoint. -/
@[expose] noncomputable def companion (d : ℝ → ℝ) (K x : ℝ) : ℝ :=
  d x * ∫ s in K..x, (d s ^ 2)⁻¹

/-- The corresponding first derivative formula. -/
@[expose] noncomputable def companionJet (d dp : ℝ → ℝ) (K x : ℝ) : ℝ :=
  dp x * (∫ s in K..x, (d s ^ 2)⁻¹) + (d x)⁻¹

theorem hasDerivWithinAt_companion {K T x : ℝ} {d dp : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (companion d K) (companionJet d dp K x) (Icc K T) x := by
  have hdc : ContinuousOn d (Icc K T) := fun y hy => (hd y hy).continuousWithinAt
  have hci : ContinuousOn (fun y => (d y ^ 2)⁻¹) (Icc K T) :=
    (hdc.pow 2).inv₀ (fun y hy => pow_ne_zero 2 (hne y hy))
  have hi := FiniteWeberVolterra.primitive_hasDerivWithinAt_right hci hx
  apply ((hd x hx).mul hi).congr_deriv
  dsimp only [companionJet]
  field_simp [hne x hx]

theorem hasDerivWithinAt_companionJet {K T x : ℝ} {V d dp : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hdp : ∀ y ∈ Icc K T, HasDerivWithinAt dp (V y * d y) (Icc K T) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (hx : x ∈ Icc K T) :
    HasDerivWithinAt (companionJet d dp K) (V x * companion d K x) (Icc K T) x := by
  have hi := FiniteWeberVolterra.primitive_hasDerivWithinAt_right
    ((show ContinuousOn d (Icc K T) from fun y hy => (hd y hy).continuousWithinAt).pow 2 |>.inv₀
      (fun y hy => pow_ne_zero 2 (hne y hy))) hx
  apply (((hdp x hx).mul hi).add ((hd x hx).inv (hne x hx))).congr_deriv
  simp only [companion, Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv]
  ring

theorem companion_left (d : ℝ → ℝ) (K : ℝ) : companion d K K = 0 := by
  simp only [companion, intervalIntegral.integral_same, mul_zero]

theorem companionJet_left (d dp : ℝ → ℝ) (K : ℝ) :
    companionJet d dp K K = (d K)⁻¹ := by
  simp only [companionJet, intervalIntegral.integral_same, mul_zero, zero_add]

theorem companion_wronskian (d dp : ℝ → ℝ) (K : ℝ) {x : ℝ} (hne : d x ≠ 0) :
    companion d K x * dp x - companionJet d dp K x * d x = -1 := by
  dsimp only [companion, companionJet]
  field_simp [hne]
  ring

theorem continuousOn_companion {K T : ℝ} {d dp : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) :
    ContinuousOn (companion d K) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_companion hd hne hx).continuousWithinAt

theorem continuousOn_companionJet {K T : ℝ} {V d dp : ℝ → ℝ}
    (hd : ∀ y ∈ Icc K T, HasDerivWithinAt d (dp y) (Icc K T) y)
    (hdp : ∀ y ∈ Icc K T, HasDerivWithinAt dp (V y * d y) (Icc K T) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) :
    ContinuousOn (companionJet d dp K) (Icc K T) :=
  fun _ hx => (hasDerivWithinAt_companionJet hd hdp hne hx).continuousWithinAt

end GiantVortex.ScalarReductionOfOrder
end
