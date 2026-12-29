module

public import GiantVortex.RightTangentPlane

/-! The same two normalized Jacobi modes work at every late cutoff.
The identified planar family is the comparator for all large radii and
all physical radii of the full minimizers above the degree threshold. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

theorem exists_canonical_tangent :
    ∃ G H : Ioo (0 : ℝ) 4 → ℝ,
      (∀ β, 0 < G β ∧ 0 < H β) ∧ Continuous G ∧ Continuous H ∧
      (∀ β, Tendsto (fun y : ℝ => (interfaceOrbit β).2 y /
          (G β * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun y : ℝ => (1 - (interfaceOrbit β).1 y) /
          (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y))) atTop (𝓝 (1 : ℝ))) ∧
      ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → ∀ D : ℝ,
      ∃ b : ℝ, 0 < b ∧ D < b ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∃ Z : (β : J) → Modes β.val, (∀ β : J, normalizedModes (Z β)) ∧
      ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
        ∃ C : ℝ, 0 < C ∧ ∀ (β : Ioo (0:ℝ) 4) (hβ : β ∈ J),
        ∃ T : ℝ × ℝ → ExteriorC2Space β K, chartOn β K none (G β,H β) b T ∧
          basePoint T ∧ spansRight (Z ⟨β,hβ⟩) K ∧ tangentPlane T (Z ⟨β,hβ⟩) ∧
          (∀ R : ℝ, R₀ ≤ R → ∃ U, chartOn β K (some R) (G β,H β) b U ∧ compared R C U T) ∧
          ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            R₀ ≤ R ∧ ∃ F, chartOn β K (some R) (G β,H β) b F ∧ compared R C F T := by
  obtain ⟨G,H,hp,hG,hH,ht,hcmp⟩ := exists_canonical_comparison
  refine ⟨G,H,hp,hG,hH,ht,?_⟩
  intro J hJ D
  obtain ⟨B,_,S,_,hi⟩ := uniform_planar_identification J hJ
  obtain ⟨b,hb,hD,K₁,hK₁,R₀,hR₀,N,hN,hc⟩ := hcmp J hJ (max D B)
  let Z : (β : J) → Modes β.val := fun β => Classical.choose (hi β.val β.property)
  have hz := fun β : J => Classical.choose_spec (hi β.val β.property)
  refine ⟨b,hb,(le_max_left _ _).trans_lt hD,max K₁ S,hK₁.trans (le_max_left _ _),
    R₀,hR₀,N,hN,Z,fun β => (hz β).1,?_⟩
  intro K hK
  obtain ⟨hk,hs⟩ := max_le_iff.mp hK
  obtain ⟨C,hC,hall⟩ := hc K hk
  refine ⟨C,hC,?_⟩
  intro β hβ
  obtain ⟨T,hT,hr⟩ := hall β hβ
  obtain ⟨hspan,hid⟩ := (hz ⟨β,hβ⟩).2 K hs
  obtain ⟨hbase,hplane⟩ := hid (G β) (H β) b (limits_of_ratios (hp β) (ht β))
    ((le_max_right _ _).trans hD.le) T hT
  exact ⟨T,hT,hbase,hspan,hplane,hr⟩

end GiantVortex.RightTail
end
