module

public import GiantVortex.RadialSharpExteriorDecay
public import GiantVortex.ScalarRadialExponentialDerivatives
import GiantVortex.RadialScalarCapBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two exact exterior equations propagate their value envelopes to C² envelopes. -/

public section
open Set
namespace GiantVortex.RadialExterior

theorem exterior_radial_jet_bounds {n : ℕ} {β a rateG rateH A : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (ha : 1 ≤ a) (hrateG : 0 ≤ rateG) (hrateH : 0 ≤ rateH) (hrates : rateH ≤ 2 * rateG)
    (hA : 0 ≤ A)
    (hG : ∀ u ∈ Ici a, 0 ≤ (n : ℝ) / u * U.2 u ∧
      (n : ℝ) / u * U.2 u ≤ Real.exp (-rateG * (u - a)))
    (hH : ∀ u ∈ Ici a, 0 ≤ 1 - U.1 u ∧
      1 - U.1 u ≤ A * Real.exp (-rateH * (u - a))) :
    let Γ : ℝ → ℝ := fun u => (n : ℝ) / u * U.2 u
    let H : ℝ → ℝ := fun u => 1 - U.1 u
    (∀ u ∈ Ici a, |Γ u| ≤ 13 * Real.exp (-rateG * (u - a)) ∧
      |deriv Γ u| ≤ 13 * Real.exp (-rateG * (u - a)) ∧
      |deriv (deriv Γ) u| ≤ 13 * Real.exp (-rateG * (u - a))) ∧
    (∀ u ∈ Ici a, |H u| ≤ (28 * A + 3) * Real.exp (-rateH * (u - a)) ∧
      |deriv H u| ≤ (28 * A + 3) * Real.exp (-rateH * (u - a)) ∧
      |deriv (deriv H) u| ≤ (28 * A + 3) * Real.exp (-rateH * (u - a))) := by
  let Γ : ℝ → ℝ := fun u => (n : ℝ) / u * U.2 u
  let H : ℝ → ℝ := fun u => 1 - U.1 u
  obtain ⟨hΓreg, hHreg, heq⟩ := exterior_classical_equations hn hU hmin
  have hu0 : ∀ u ∈ Ici a, 0 < u := fun u hu => lt_of_lt_of_le (by norm_num) (ha.trans hu)
  have hφ : ∀ u ∈ Ici a, 0 ≤ U.1 u ∧ U.1 u ≤ 1 := fun u hu =>
    ⟨(hU.2.2.2.1 u (hu0 u hu)).1,
      RadialCap.scalar_le_one_of_minimum hβ hU hmin u (hu0 u hu)⟩
  have hGabs : ∀ u ∈ Ici a, |Γ u| ≤ 1 * Real.exp (-rateG * (u - a)) := by
    intro u hu
    rw [abs_of_nonneg (hG u hu).1, one_mul]
    exact (hG u hu).2
  have hHabs : ∀ u ∈ Ici a, |H u| ≤ A * Real.exp (-rateH * (u - a)) := by
    intro u hu
    rw [abs_of_nonneg (hH u hu).1]
    exact (hH u hu).2
  have hFG : ∀ u ∈ Ici a,
      |(u⁻¹ ^ 2 + 2 * U.1 u ^ 2) * Γ u| ≤ 3 * Real.exp (-rateG * (u - a)) := by
    intro u hu
    have hi0 : 0 ≤ u⁻¹ := inv_nonneg.mpr (hu0 u hu).le
    have hi1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (ha.trans hu)
    have hi2 : u⁻¹ ^ 2 ≤ 1 := by nlinarith only [hi0, hi1]
    have hp2 : U.1 u ^ 2 ≤ 1 := by nlinarith only [(hφ u hu).1, (hφ u hu).2]
    have hc : u⁻¹ ^ 2 + 2 * U.1 u ^ 2 ≤ 3 := by linarith only [hi2, hp2]
    have hc0 : 0 ≤ u⁻¹ ^ 2 + 2 * U.1 u ^ 2 := by positivity
    rw [abs_of_nonneg (mul_nonneg hc0 (hG u hu).1)]
    exact mul_le_mul hc (hG u hu).2 (hG u hu).1 (by norm_num)
  have hforce : ∀ u ∈ Ici a,
      Γ u ^ 2 * U.1 u ≤ Real.exp (-rateH * (u - a)) := by
    intro u hu
    have hsq := (sq_le_sq₀ (hG u hu).1 (Real.exp_pos _).le).mpr (hG u hu).2
    have heqexp : Real.exp (-rateG * (u - a)) ^ 2 = Real.exp (-(2 * rateG) * (u - a)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [heqexp] at hsq
    calc
      Γ u ^ 2 * U.1 u ≤ Γ u ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hφ u hu).2
      _ ≤ Real.exp (-(2 * rateG) * (u - a)) := hsq
      _ ≤ Real.exp (-rateH * (u - a)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hrates) (sub_nonneg.mpr hu))
  have hFH : ∀ u ∈ Ici a,
      |β * U.1 u * (1 + U.1 u) * H u - Γ u ^ 2 * U.1 u| ≤
        (8 * A + 1) * Real.exp (-rateH * (u - a)) := by
    intro u hu
    have hp0 := (hφ u hu).1
    have hp2 : U.1 u * (1 + U.1 u) ≤ 2 := by
      nlinarith only [hp0, (hφ u hu).2, sq_nonneg (U.1 u - 1)]
    have hp : 0 ≤ U.1 u * (1 + U.1 u) := mul_nonneg hp0 (by linarith only [hp0])
    have hV : β * U.1 u * (1 + U.1 u) ≤ 8 := by
      calc
        β * U.1 u * (1 + U.1 u) = β * (U.1 u * (1 + U.1 u)) := mul_assoc _ _ _
        _ ≤ 4 * 2 := mul_le_mul hβ4 hp2 hp (by norm_num)
        _ = 8 := by norm_num
    have hV0 : 0 ≤ β * U.1 u * (1 + U.1 u) := by positivity
    calc
      |β * U.1 u * (1 + U.1 u) * H u - Γ u ^ 2 * U.1 u| ≤
          |β * U.1 u * (1 + U.1 u) * H u| + |Γ u ^ 2 * U.1 u| := abs_sub _ _
      _ = β * U.1 u * (1 + U.1 u) * H u + Γ u ^ 2 * U.1 u := by
        rw [abs_of_nonneg (mul_nonneg hV0 (hH u hu).1),
          abs_of_nonneg (mul_nonneg (sq_nonneg _) hp0)]
      _ ≤ 8 * (A * Real.exp (-rateH * (u - a))) + Real.exp (-rateH * (u - a)) :=
        add_le_add (mul_le_mul hV (hH u hu).2 (hH u hu).1 (by norm_num)) (hforce u hu)
      _ = (8 * A + 1) * Real.exp (-rateH * (u - a)) := by ring
  have hGder := ScalarRadial.exponential_derivative_bounds
    (f := Γ) (A := 1) (B := 3) ha hrateG (by norm_num) (by norm_num) hΓreg
    (fun u hu => (heq u (hu0 u hu)).1) hGabs hFG
  have hHder := ScalarRadial.exponential_derivative_bounds
    (f := H) (A := A) (B := 8 * A + 1) ha hrateH hA (by positivity) hHreg
    (fun u hu => (heq u (hu0 u hu)).2) hHabs hFH
  constructor
  · intro u hu
    have he := (Real.exp_pos (-rateG * (u - a))).le
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [hGabs u hu, he]
    · nlinarith only [(hGder u hu).1, he]
    · convert (hGder u hu).2 using 1
      norm_num
  · intro u hu
    have he := (Real.exp_pos (-rateH * (u - a))).le
    have hAe := mul_nonneg hA he
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [hHabs u hu, he, hAe]
    · nlinarith only [(hHder u hu).1, he, hAe]
    · nlinarith only [(hHder u hu).2]

end GiantVortex.RadialExterior
end
