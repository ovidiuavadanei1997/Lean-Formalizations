module

public import GiantVortex.ModifiedBesselKRecurrences
public import GiantVortex.HyperbolicLaplaceGaussianBounds
import Mathlib.Tactic.Linarith

/-! A common sharp upper-bound scale for K₀, K₁, and the first derivatives
of their literal local integral representatives at arguments at least one. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem exists_K_zero_one_first_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Ioi (0 : ℝ), 1 ≤ (x : ℝ) →
      let M0 : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)
      let M1 : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-z * Real.cosh t)
      |K 0 x| ≤ C * Real.exp (-(x : ℝ)) / Real.sqrt x ∧
        |K 1 x| ≤ C * Real.exp (-(x : ℝ)) / Real.sqrt x ∧
        |deriv M0 x| ≤ C * Real.exp (-(x : ℝ)) / Real.sqrt x ∧
        |deriv M1 x| ≤ C * Real.exp (-(x : ℝ)) / Real.sqrt x := by
  obtain ⟨C0, hC0, h0⟩ := HyperbolicLaplace.exists_integral_cosh_pow_exp_bound 0
  obtain ⟨C1, hC1, h1⟩ := HyperbolicLaplace.exists_integral_cosh_pow_exp_bound 1
  obtain ⟨C2, hC2, h2⟩ := HyperbolicLaplace.exists_integral_cosh_pow_exp_bound 2
  refine ⟨C0 + C1 + C2, by linarith, ?_⟩
  intro x hx
  dsimp only
  have hscale : ∀ c : ℝ, c ≤ C0 + C1 + C2 →
      c * Real.exp (-(x : ℝ)) / Real.sqrt x ≤
        (C0 + C1 + C2) * Real.exp (-(x : ℝ)) / Real.sqrt x :=
    fun c hc => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hK0 : |K 0 x| ≤ C0 * Real.exp (-(x : ℝ)) / Real.sqrt x := by
    rw [abs_of_pos (K_pos 0 x), K_zero_eq_integral]
    simpa only [pow_zero, one_mul] using (h0 x hx).2
  have hK1 : |K 1 x| ≤ C1 * Real.exp (-(x : ℝ)) / Real.sqrt x := by
    rw [abs_of_pos (K_pos 1 x), K_one_eq_integral]
    simpa only [pow_one] using (h1 x hx).2
  refine ⟨hK0.trans (hscale C0 (by linarith)), hK1.trans (hscale C1 (by linarith)), ?_, ?_⟩
  · rw [(hasDerivAt_integral_K_zero x).deriv, abs_neg]
    exact hK1.trans (hscale C1 (by linarith))
  · have hd := (HyperbolicLaplace.hasDerivAt_moment x.property 1).deriv
    simp only [pow_one, show (1 : ℕ) + 1 = 2 from rfl] at hd
    rw [hd, abs_neg, abs_of_nonneg (h2 x hx).1]
    exact (h2 x hx).2.trans (hscale C2 (by linarith))

end GiantVortex.ModifiedBessel
end
