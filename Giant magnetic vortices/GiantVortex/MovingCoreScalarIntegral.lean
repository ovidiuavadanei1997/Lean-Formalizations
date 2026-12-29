module

public import GiantVortex.RadialUniformCoreScalarIntegral
public import GiantVortex.SublinearQuarterWindows
public import GiantVortex.MovingPowerGaussianAbsorption
public import GiantVortex.RadialRadiusThreshold
import Mathlib.Tactic.Linarith

/-! Uniform disappearance of the physical far core at a positive sublinear moving cutoff. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem tendsto_pow_mul_moving_gaussian (C : ℝ) (k : ℕ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun R : ℝ => C * R ^ k * Real.exp (-c * (R ^ α) ^ 2)) atTop (𝓝 0) := by
  have ht := (GaussianPolynomialAbsorption.tendsto_rpow_mul_exp_neg_rpow (k : ℝ) hc
    (mul_pos hα (by norm_num : (0 : ℝ) < 2))).const_mul C
  refine (show Tendsto (fun R : ℝ => C * (R ^ (k : ℝ) * Real.exp (-c * R ^ (α * 2))))
    atTop (𝓝 0) by simpa only [mul_zero] using ht).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  simp only [Real.rpow_natCast, Real.rpow_mul hR, Real.rpow_two, mul_assoc]

theorem exists_uniform_moving_core_integral_small (b : ℝ) (hb : 0 < b)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 6 ≤ N,
      ∀ (n : ℕ) (hn : N ≤ n) (β : ℝ) (hβb : b ≤ β), β ≤ 4 →
      ∀ (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β U)
        (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (by omega) (hb.trans_le hβb) hU hmin
        1 ≤ R - R ^ α ∧
          MemLp (fun r => (1 + (R - r) ^ 2) * U.1 r) 2
            (volume.restrict (Ioc 0 (R - R ^ α))) ∧
          MemLp (deriv (deriv U.1)) 2 (volume.restrict (Ioc 0 (R - R ^ α))) ∧
          (∫ r in Ioc (0 : ℝ) (R - R ^ α),
            ((1 + (R - r) ^ 2) * U.1 r) ^ 2 + deriv (deriv U.1) r ^ 2) < ε := by
  obtain ⟨L, _, c, hc, C, _, N₀, hN₀, hbound⟩ := exists_uniform_core_scalar_integral_bound b hb
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((RadialCore.eventually_quarter_core_window α L 0 hα hα1).and
      ((tendsto_pow_mul_moving_gaussian C 9 hc hα).eventually_lt_const hε))
  obtain ⟨N₁, _, hlarge⟩ := RadialCore.exists_uniform_radius_ge b hb (max T 0) (le_max_right _ _)
  refine ⟨max N₀ N₁, hN₀.trans (le_max_left _ _), ?_⟩
  intro n hn β hβb hβ4 U hU hmin R
  have hchar := (radialMagneticRadius_characterization (show 2 ≤ n by omega)
    (hb.trans_le hβb) hU hmin R).mpr rfl
  have hpoint := hT R ((le_max_left T 0).trans
    (hlarge n (by omega) β hβb hβ4 U hU hmin R hchar.1 hchar.2))
  have hI := (hbound n (by omega) β hβb hβ4 U hU hmin).2 (R ^ α)
    ⟨hpoint.1.2.2.2, hpoint.1.2.2.1⟩
  exact ⟨by linarith only [hpoint.1.2.1, hpoint.1.2.2.1], hI.1, hI.2.1,
    hI.2.2.trans_lt hpoint.2⟩

end GiantVortex.RadialOrigin
end
