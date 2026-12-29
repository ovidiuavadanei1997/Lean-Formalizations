module

public import GiantVortex.TerminalWKBRayExtension
public import GiantVortex.TerminalWKBVolterra
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Ring

/-! Ray extension and reflection preserve the literal weighted error mass. -/

public section
open Set MeasureTheory
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator

theorem reflectedDensity_rightExtension {L x : ℝ} (p E : ℝ → ℝ) (hx : x ≤ -L) :
    reflectedDensity (rightExtension L p) (rightExtension L E) x = reflectedDensity p E x := by
  have hneg : L ≤ -x := by simpa only [neg_neg] using neg_le_neg hx
  simp only [reflectedDensity, rightExtension_eq p hneg, rightExtension_eq E hneg]

theorem integrableOn_reflectedDensity_rightExtension {L : ℝ} {p E : ℝ → ℝ}
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L))) :
    IntegrableOn (reflectedDensity (rightExtension L p) (rightExtension L E)) (Iic (-L)) := by
  exact hi.congr_fun (fun _ hx => (reflectedDensity_rightExtension p E hx).symm) measurableSet_Iic

theorem cumulativeMass_rightExtension {L x : ℝ} (p E : ℝ → ℝ) (hx : x ≤ -L) :
    cumulativeMass (reflectedDensity (rightExtension L p) (rightExtension L E)) x =
      cumulativeMass (reflectedDensity p E) x := by
  exact setIntegral_congr_fun measurableSet_Iic (fun _ ht => reflectedDensity_rightExtension p E (ht.trans hx))

theorem integrableOn_reflectedDensity {L : ℝ} {p E : ℝ → ℝ}
    (hi : IntegrableOn (fun η => |E η| / p η) (Ici L)) :
    IntegrableOn (reflectedDensity p E) (Iic (-L)) := by
  have hr : IntegrableOn (fun t => |E (-t)| / p (-t)) (Iic (-L)) :=
    (show IntegrableOn (fun η => |E η| / p η) (Ici (-(-L))) from by simpa only [neg_neg] using hi).comp_neg_Iic
  change Integrable (fun t => |E (-t)| / (2 * p (-t))) (volume.restrict (Iic (-L)))
  simpa only [div_div, mul_comm] using hr.div_const (2 : ℝ)

theorem cumulativeMass_eq_half_tail (p E : ℝ → ℝ) (M : ℝ) :
    cumulativeMass (reflectedDensity p E) (-M) =
      (∫ η in Ici M, |E η| / p η) / 2 := by
  change (∫ t in Iic (-M), |E (-t)| / (2 * p (-t))) = _
  rw [integral_comp_neg_Iic (-M) (fun η => |E η| / (2 * p η)), neg_neg,
    ← integral_Ici_eq_integral_Ioi, ← integral_div]
  simp only [div_div, mul_comm]

end GiantVortex.TerminalWKB
end
