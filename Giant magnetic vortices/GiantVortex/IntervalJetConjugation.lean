module

public import GiantVortex.IntervalJetMultiplication
public import GiantVortex.RadiusSquareRootMultiplier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal multiplication on both sides of an intrinsic interval operator.
All maps are locally constructed linear maps, with their full first jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.IntervalC1

theorem exists_conjugation {K T : ℝ} (hKT : K < T) (a : Jet K T)
    (b : C(Icc K T, ℝ)) (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T) :
    ∃ Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
        value (Shat F) x = value a x * value (S (b * F)) x ∧
        velocity (Shat F) x = velocity a x * value (S (b * F)) x +
          value a x * velocity (S (b * F)) x :=
  let B : C(Icc K T, ℝ) →ₗ[ℝ] C(Icc K T, ℝ) :=
    { toFun := fun F => b * F
      map_add' := fun F G => mul_add b F G
      map_smul' := fun c F => ContinuousMap.ext (fun x => mul_left_comm (b x) c (F x)) }
  ⟨(multiplicationLinearMap hKT a).comp (S.comp B),
    fun F x => ⟨value_multiply hKT.le a (S (b * F)) x,
      velocity_multiply hKT.le a (S (b * F)) x⟩⟩

theorem exists_sqrt_conjugation {K T R : ℝ} (hKT : K < T) (hTR : T < R)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T) :
    ∃ Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      ∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
        (∀ x : Icc K T, Fhalf x = Real.sqrt (R-x) * F x) ∧
        (∀ x : Icc K T, value (Shat F) x = (Real.sqrt (R-x))⁻¹ * value (S Fhalf) x) ∧
        (∀ x : Icc K T, velocity (Shat F) x =
          ((Real.sqrt (R-x))⁻¹ / (2*(R-x))) * value (S Fhalf) x +
          (Real.sqrt (R-x))⁻¹ * velocity (S Fhalf) x) :=
  let a : ℝ → ℝ := fun x => (Real.sqrt (R-x))⁻¹
  let ap : ℝ → ℝ := fun x => (Real.sqrt (R-x))⁻¹ / (2*(R-x))
  have ha : ∀ x ∈ Icc K T, HasDerivWithinAt a (ap x) (Icc K T) x :=
    fun x hx => (RadiusSquareRootMultiplier.inverse_sqrt_hasDerivAt (hx.2.trans_lt hTR)).hasDerivWithinAt
  have hac : ContinuousOn a (Icc K T) := fun x hx => (ha x hx).continuousWithinAt
  have hapc : ContinuousOn ap (Icc K T) :=
    hac.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun x hx => (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr (hx.2.trans_lt hTR))).ne')
  let aJ : Jet K T := ofFunctions a ap hac hapc ha
  let b : C(Icc K T, ℝ) := ⟨fun x => Real.sqrt (R-x),
    Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)⟩
  (exists_conjugation hKT aJ b S).imp (fun Shat hShat => fun F =>
    ⟨b * F, fun _ => rfl, fun x => (hShat F x).1, fun x => (hShat F x).2⟩)

end GiantVortex.IntervalC1
end
