module

public import GiantVortex.EmptyCoreFrobenius
public import GiantVortex.EmptyCoreCoefficientCalculus
public import GiantVortex.ReflectedIntervalJets
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The radial symbol is continuous and its radial derivative has the reflected sign. -/

public section
open Set
namespace GiantVortex.EmptyCore

theorem radial_symbol_continuousOn (n : ℕ) (R β : ℝ) (hR : R ≠ 0) :
    ContinuousOn (fun u : ℝ => Real.sqrt (((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β -
      1 / (4 * u ^ 2))) (Ioi 0) := by
  have h := (RadialFrobenius.potential_continuousOn n
    (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))).sqrt
  apply h.congr
  intro u hu
  exact congrArg Real.sqrt (potential_specialization n R β u hR hu.ne').symm

theorem radial_symbol_hasDerivAt (n : ℕ) (R β : ℝ) {u : ℝ} (hu : 0 < u)
    (hV : 0 < ((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2)) :
    HasDerivAt
      (fun t : ℝ => Real.sqrt (((n : ℝ) / t - n * t / R ^ 2) ^ 2 - β - 1 / (4 * t ^ 2)))
      (-(2 * ((n : ℝ) / u - n * u / R ^ 2) * ((n : ℝ) / u ^ 2 + n / R ^ 2) -
        1 / (2 * u ^ 3)) /
        (2 * Real.sqrt (((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2)))) u := by
  have he := potential_hasDerivAt (n : ℝ) R β (R - u) (by simpa only [sub_sub_cancel] using hu.ne')
  have hr := ReflectedIntervalJets.hasDerivAt_reflect (R := R) (u := u) he
  simp only [sub_sub_cancel] at hr
  exact hr.sqrt hV.ne'

end GiantVortex.EmptyCore
end
