module

public import GiantVortex.EmptyCoreUniformParameters
public import GiantVortex.EmptyCoreNormalizedHalfWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform Gaussian and first-jet estimates for the actual normalized regular state.
The numerical constants are selected before the left endpoint K. -/

public section
open Set
namespace GiantVortex.EmptyCore
open RadialFrobenius

/-- The constructed regular branch has common Gaussian and half-radius first-jet bounds,
uniform over the full radial minimizers and over all sufficiently large left endpoints. -/
theorem exists_uniform_regular_gaussian
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, 0 < B ∧ ∃ K₀ : ℝ, 4 ≤ K₀ ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let af := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - (β : ℝ) / 4
        let bf := (n : ℝ) ^ 2 / (4 * R ^ 4)
        let D := normalizedValueMap n af bf K R
        let E := normalizedJetMap n af bf K R
        K < R ∧
          (∀ x : Ico K R, 0 < D x ∧
            ((x : ℝ) ≤ R / 2 → |E x| ≤ B * (1 + (x : ℝ)) * D x)) ∧
          (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
            D y / D x ≤ Real.exp (-a * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) := by
  obtain ⟨m, hm, Kcore, _hKcore, hcore⟩ := exists_uniform_core_parameters J hJ
  refine ⟨m / 8, div_pos hm (by norm_num), (1 + 16 / m) * 32,
    mul_pos (add_pos zero_lt_one (div_pos (by norm_num) hm)) (by norm_num),
    max 4 Kcore, le_max_left _ _, ?_⟩
  intro K hK
  obtain ⟨Nc, hNc, hcdata⟩ := hcore K ((le_max_right _ _).trans hK)
  obtain ⟨Ns, _hNs, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ 1 zero_lt_one
  refine ⟨max Nc Ns, hNc.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R af bf D E
  exact
    have hK4 : 4 ≤ K := (le_max_left _ _).trans hK
    have hdata : K < R ∧ 1 ≤ K ∧ 4 ≤ m * K ∧ m ≤ (n : ℝ) / R ^ 2 :=
      hcdata β hβ n ((le_max_left _ _).trans hn) U hU hmin
    have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hNc.trans ((le_max_left _ _).trans hn))
    have hν2 : Real.sqrt (β : ℝ) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [β.property.2]⟩
    have hsmall : |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| < 1 :=
      hs ⟨β, hβ⟩ n ((le_max_right _ _).trans hn) U hU hmin
    have hsmall' : 2 * ((n : ℝ) / R ^ 2) - Real.sqrt (β : ℝ) < 1 :=
      by simpa only [mul_div_assoc] using (abs_lt.mp hsmall).2
    have hupper : (n : ℝ) / R ^ 2 ≤ 2 := by linarith only [hsmall', hν2]
    ⟨hdata.1,
      (fun x => ⟨(normalized_log_bounds n hn1 β.property.2.le hm hK4
        hdata.2.2.1 hdata.1 hdata.2.2.2 x).1,
        normalized_half_window_jet_bound n hn1 β.property.1.le β.property.2.le hm
          hK4 hdata.2.2.1 hdata.1 hdata.2.2.2 hupper x⟩),
      normalized_gaussian_ratio n hn1 β.property.2.le hm hK4
        hdata.2.2.1 hdata.1 hdata.2.2.2⟩

end GiantVortex.EmptyCore
end
