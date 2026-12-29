module

public import GiantVortex.ActualScalarGaussianBoundsFrame
import Mathlib.Tactic.Linarith

/-! Uniform estimates for every actual normalized regular-origin frame. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarGaussianBounds
open RadialFrobenius

/-- Uniform source data apply to the same regular state used by every characterized inverse. -/
theorem exists_regular_estimates (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ a : ℝ, 0 < a ∧ ∃ l : ℝ, 0 < l ∧ ∃ B : ℝ, 0 < B ∧
      ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        ∀ (hKR : K < R) (D E : C(Ico K R, ℝ)) (d dp : ℝ → ℝ),
          D ⟨K, le_rfl, hKR⟩ = 1 →
          (∀ x : Ico K R, d x = D x ∧ dp x = E x) →
          (∀ x : Ico K R,
            HasDerivWithinAt d (E x) (Ico K R) (x : ℝ) ∧
            HasDerivWithinAt dp
              ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 -
                (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ)) →
          (∃ z : ℝ, 0 < z ∧ Tendsto
            (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
            (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 z)) →
          (∀ x : Ico K R, 0 < d x ∧ l * (1 + (x : ℝ)) ≤ -dp x / d x ∧
            ((x : ℝ) ≤ R / 2 → |dp x| ≤ B * (1 + (x : ℝ)) * d x)) ∧
          (∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
            d y / d x ≤ Real.exp (-a * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2))) ∧
          let af := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - (β : ℝ) / 4
          let bf := (n : ℝ) ^ 2 / (4 * R ^ 4)
          (∀ x : Ico K R, D x = normalizedValueMap n af bf K R x) ∧
            ∀ x : Ico K R, E x = normalizedJetMap n af bf K R x := by
  obtain ⟨a, ha, B, hB, K₁, hK₁, hgauss⟩ := EmptyCore.exists_uniform_regular_gaussian J hJ
  obtain ⟨m, hm, K₂, _hK₂, hcore⟩ := EmptyCore.exists_uniform_core_parameters J hJ
  refine ⟨a, ha, m / 4, div_pos hm (by norm_num), B, hB,
    max K₁ K₂, hK₁.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨N₁, hN₁, hgaussK⟩ := hgauss K ((le_max_left _ _).trans hK)
  obtain ⟨N₂, _hN₂, hcoreK⟩ := hcore K ((le_max_right _ _).trans hK)
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R hKR D E d dp hDK hvalues hjets hlim
  obtain ⟨z, _hz, hzlim⟩ := hlim
  have hK4 : 4 ≤ K := hK₁.trans ((le_max_left _ _).trans hK)
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hN₁.trans ((le_max_left _ _).trans hn))
  have hnorm := frame_eq_normalized n hn1 β
    (ne_of_gt (by linarith only [hK4, hKR] : 0 < R)) hKR D E d dp hvalues hjets hzlim hDK
  have hg := hgaussK β hβ n ((le_max_left _ _).trans hn) U hU hmin
  have hcoredata := hcoreK β hβ n ((le_max_right _ _).trans hn) U hU hmin
  have hlog := EmptyCore.normalized_log_bounds n hn1 β.property.2.le hm hK4
    hcoredata.2.2.1 hKR hcoredata.2.2.2
  refine ⟨?_, ?_, hnorm⟩
  · exact fun x => by
      simpa only [(hvalues x).1, (hvalues x).2, hnorm.1 x, hnorm.2 x] using
        And.intro (hg.2.1 x).1 (And.intro (hlog x).2.1 (hg.2.1 x).2)
  · exact fun x y hxy => by
      simpa only [(hvalues x).1, (hvalues y).1, hnorm.1 x, hnorm.1 y] using hg.2.2 x y hxy

end GiantVortex.ActualScalarGaussianBounds
end
