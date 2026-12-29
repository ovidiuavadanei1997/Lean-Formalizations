module

public import GiantVortex.RightControlConsequences

/-! The quantitative right-tail charts. The radius and degree thresholds
for parameter control may depend on the fixed cutoff. They are chosen
before the coupling and before the minimizer. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

theorem exists_canonical_control :
    ∃ G H : Ioo (0 : ℝ) 4 → ℝ,
      (∀ β, 0 < G β ∧ 0 < H β) ∧ Continuous G ∧ Continuous H ∧
      (∀ β, Tendsto (fun y : ℝ => (interfaceOrbit β).2 y /
          (G β * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun y : ℝ => (1 - (interfaceOrbit β).1 y) /
          (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y))) atTop (𝓝 (1 : ℝ))) ∧
      ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → ∀ D : ℝ,
      ∃ b : ℝ, 0 < b ∧ D < b ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∃ Z : (β : J) → Modes β.val, (∀ β : J, normalizedModes (Z β)) ∧
      ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
        ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ (β : Ioo (0:ℝ) 4) (hβ : β ∈ J),
        ∃ T : ℝ × ℝ → ExteriorC2Space β K, chartOn β K none (G β,H β) b T ∧
          basePoint T ∧ spansRight (Z ⟨β,hβ⟩) K ∧ tangentPlane T (Z ⟨β,hβ⟩) ∧
          parameterControl T ∧ ∃ M, planarBounds T M ∧
          (∀ R : ℝ, R₀ ≤ R → ∃ U, chartOn β K (some R) (G β,H β) b U ∧ compared R C U T ∧
            parameterControl U ∧ ∀ z ∈ disk, ‖scaledDerivative U z - M.toContinuousLinearMap‖ ≤ 1/4) ∧
          ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            R₀ ≤ R ∧ ∃ F, chartOn β K (some R) (G β,H β) b F ∧ compared R C F T ∧
              parameterControl F ∧ ∀ z ∈ disk, ‖scaledDerivative F z - M.toContinuousLinearMap‖ ≤ 1/4 := by
  obtain ⟨G,H,hp,hG,hH,ht,hall⟩ := exists_canonical_tangent
  refine ⟨G,H,hp,hG,hH,ht,?_⟩
  intro J hJ D
  obtain ⟨b,hb,hD,K₁,hK₁,R₁,hR₁,_,_,Z,hZ,hfam⟩ := hall J hJ D
  obtain ⟨K₂,_,hlin⟩ := uniform_scaled_derivative J hJ b hb
  refine ⟨b,hb,hD,max K₁ K₂,hK₁.trans (le_max_left _ _),Z,hZ,?_⟩
  intro K hK
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hK
  obtain ⟨C,hC,hcmp⟩ := hfam K hk₁
  let R₀ := max R₁ (8 * Real.exp (4*(K:ℝ)) * C)
  have hR₀ : 1 ≤ R₀ := hR₁.trans (le_max_left _ _)
  obtain ⟨N,hN,hr⟩ := RadialExterior.exists_uniform_magneticRadius_ge R₀
    (zero_lt_one.trans_le hR₀)
  refine ⟨C,hC,R₀,hR₀,N,hN,?_⟩
  intro β hβ
  obtain ⟨T,hT,hbase,hspan,hplane,hR,_⟩ := hcmp β hβ
  obtain ⟨M,hm⟩ := hlin K hk₂ β hβ (G β,H β) T hT
  have hrad (R : ℝ) (h : R₀ ≤ R) :
      ∃ U, chartOn β K (some R) (G β,H β) b U ∧ compared R C U T ∧
        parameterControl U ∧ ∀ z ∈ disk, ‖scaledDerivative U z - M.toContinuousLinearMap‖ ≤ 1/4 := by
    obtain ⟨hr₁,hl⟩ := max_le_iff.mp h
    obtain ⟨U,hU,he⟩ := hR R hr₁
    have hpos := zero_lt_one.trans_le (hR₀.trans h)
    have ho := radial_oscillation hm hT.2.1 hU.2.1 he hpos hl
    exact ⟨U,hU,he,control_of_oscillation hm.2.1 hU.2.1 ho,ho⟩
  refine ⟨T,hT,hbase,hspan,hplane,planar_control hm hT.2.1,M,hm,hrad,?_⟩
  intro n hn U hU hmin
  have h := hr β n hn U hU hmin
  exact ⟨h,hrad _ h⟩

end GiantVortex.RightTail
end
