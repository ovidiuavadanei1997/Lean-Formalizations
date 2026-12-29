module

public import GiantVortex.RadialScalarMonotonicityOfMinimum
public import GiantVortex.RadialTranslationCalculus
import Mathlib.Tactic.Linarith

/-! Actual weak signs of physical radial translates, produced from full minimality. -/

public section
open Set
namespace GiantVortex.RadialLimit

/-- Every positive-radius translate of an actual radial minimizer has the weak
signs needed to pass to a boundary limit. -/
theorem translated_weak_signs_of_minimum {n : ℕ} {β R y : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hr : 0 < R + y) :
    0 ≤ U.1 (R + y) ∧ U.1 (R + y) ≤ 1 ∧
      0 ≤ deriv (fun t => U.1 (R + t)) y ∧
      0 ≤ (n : ℝ) / (R + y) * U.2 (R + y) ∧
      deriv (fun t => (n : ℝ) / (R + t) * U.2 (R + t)) y ≤ 0 := by
  have hnonneg := hU.2.2.2.1 (R + y) hr
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin (R + y) hr
  have hφsign : 0 ≤ deriv (fun t => U.1 (R + t)) y := by
    simpa only [deriv_comp_const_add] using RadialScalarTurn.scalar_deriv_nonneg_of_minimum hn hβ hU hmin (R + y) hr
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hΓnonneg : 0 ≤ (n : ℝ) / (R + y) * U.2 (R + y) := mul_nonneg (div_nonneg hn0 hr.le) hnonneg.2
  have hmag := (RadialMagnetic.magnetic_monotonicity_of_minimum hn hU hmin).2.1 (R + y) hr
  have hda : deriv U.2 (R + y) ≤ 0 := nonpos_of_mul_nonpos_right hmag (inv_pos.mpr hr)
  have ha := (RadialVariation.magnetic_regularity_of_minimum hn hU hmin).1
  have haD : HasDerivAt U.2 (deriv U.2 (R + y)) (R + y) :=
    ((ha.differentiableOn (by norm_num) (R + y) hr).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have hΓD := RadialTranslationCalculus.hasDerivAt_weighted_translate (R := R) (n := (n : ℝ)) haD (ne_of_gt hr)
  have hΓderiv : deriv (fun t => (n : ℝ) / (R + t) * U.2 (R + t)) y ≤ 0 :=
    hΓD.deriv.le.trans (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (div_nonneg hn0 hr.le) hda).trans
        (mul_nonneg (div_nonneg hn0 (sq_nonneg _)) hnonneg.2)))
  exact ⟨hnonneg.1, hcap, hφsign, hΓnonneg, hΓderiv⟩

end GiantVortex.RadialLimit
end
