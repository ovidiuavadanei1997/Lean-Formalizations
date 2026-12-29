module

public import GiantVortex.RightComparisonUniform
import GiantVortex.SaturatingBesselParameters

/-! The canonical centers and the actual magnetic radii. One planar chart
serves all large radii and every full minimizer above the degree threshold. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail
open RadialExterior

theorem compact_comparison (G H : Ioo (0 : ℝ) 4 → ℝ) (hG : Continuous G) (hH : Continuous H)
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (D : ℝ) :
    ∃ b : ℝ, 0 < b ∧ D < b ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
    ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
      ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J,
      ∃ T : ℝ × ℝ → ExteriorC2Space β K, chartOn β K none (G β,H β) b T ∧
        (∀ R : ℝ, R₀ ≤ R → ∃ U, chartOn β K (some R) (G β,H β) b U ∧ compared R C U T) ∧
        ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          R₀ ≤ R ∧ ∃ F, chartOn β K (some R) (G β,H β) b F ∧ compared R C F T := by
  obtain ⟨M,hM⟩ := hJ.exists_bound_of_continuousOn (hG.abs.add hH.abs).continuousOn
  obtain ⟨hρ,hgap⟩ := margin_spec J hJ
  obtain ⟨b,hb,hD,_,_,K₁,hK₁,R₁,hR₁,_,_,hf⟩ := compact_families G H hG hH J hJ D
  obtain ⟨K₂,_,hc⟩ := comparison_threshold (margin J) |M| b hρ (abs_nonneg _) hb
  obtain ⟨_,_,R₂,_,hr⟩ := exists_saturating_bessel_parameters J hJ.closure
  have hR₀ := hR₁.trans (le_max_left R₁ R₂)
  obtain ⟨N,hN,hnR⟩ := exists_uniform_magneticRadius_ge _ (zero_lt_one.trans_le hR₀)
  refine ⟨b,hb,hD,max K₁ K₂,hK₁.trans (le_max_left _ _),max R₁ R₂,hR₀,N,hN,?_⟩
  intro K hK
  obtain ⟨k₁,k₂⟩ := max_le_iff.mp hK
  obtain ⟨C,hC,hc'⟩ := hc K k₂
  refine ⟨C,hC,?_⟩
  intro β hβ
  obtain ⟨hp,hq,_⟩ := (hf K k₁).2 β hβ
  obtain ⟨T,hT⟩ := exists_chart hp
  have ha : |G β| + |H β| ≤ |M| :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hM β hβ).trans (le_abs_self M)))
  have hrad (R : ℝ) (hR : max R₁ R₂ ≤ R) :
      ∃ U, chartOn β K (some R) (G β,H β) b U ∧ compared R C U T := by
    obtain ⟨r₁,r₂⟩ := max_le_iff.mp hR
    obtain ⟨U,hU⟩ := exists_chart (hq R r₁)
    exact ⟨U,hU,hc' β R (hgap β hβ) (hR₀.trans hR)
      ((hr β hβ _ (Or.inl rfl)).2.2 R r₂) ((hr β hβ _ (Or.inr rfl)).2.2 R r₂)
      (G β,H β) ha U T hU hT⟩
  refine ⟨T,hT,hrad,?_⟩
  intro n hn U hU hmin
  have hradius := hnR β n hn U hU hmin
  exact ⟨hradius,hrad _ hradius⟩

theorem exists_canonical_comparison :
    ∃ G H : Ioo (0 : ℝ) 4 → ℝ,
      (∀ β, 0 < G β ∧ 0 < H β) ∧ Continuous G ∧ Continuous H ∧
      (∀ β, Tendsto (fun y : ℝ => (interfaceOrbit β).2 y /
          (G β * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun y : ℝ => (1 - (interfaceOrbit β).1 y) /
          (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y))) atTop (𝓝 (1 : ℝ))) ∧
      ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → ∀ D : ℝ,
      ∃ b : ℝ, 0 < b ∧ D < b ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
        ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J,
        ∃ T : ℝ × ℝ → ExteriorC2Space β K, chartOn β K none (G β,H β) b T ∧
          (∀ R : ℝ, R₀ ≤ R → ∃ U, chartOn β K (some R) (G β,H β) b U ∧ compared R C U T) ∧
          ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            R₀ ≤ R ∧ ∃ F, chartOn β K (some R) (G β,H β) b F ∧ compared R C F T := by
  obtain ⟨G,H,hp,hG,hH,ht,_⟩ := exists_canonical_families
  exact ⟨G,H,hp,hG,hH,ht,fun J hJ D => compact_comparison G H hG hH J hJ D⟩

end GiantVortex.RightTail
end
