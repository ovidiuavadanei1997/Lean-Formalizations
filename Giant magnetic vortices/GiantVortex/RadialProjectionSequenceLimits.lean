module

public import GiantVortex.RadialWeberJetConvergence
public import GiantVortex.RadialLangerEndpointConvergence
public import GiantVortex.RadialGrowingEndpointSuppression
public import GiantVortex.EndpointProjectionLimit

/-! All seven sequential endpoint limits for the left projection. The
coefficient limits follow from exact Wronskian decomposition only after
the unconditional growing-mode suppression has been established. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_projection_sequence_limits (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
    ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
    ∀ βs : ℕ → Ioo (0 : ℝ) 4, (∀ j, βs j ∈ J) →
    ∀ β ∈ J, Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)) →
    ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
    ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ),
    ∀ hU : (∀ j, RadialAdmissible (n j) (βs j) (U j)),
    ∀ hmin : (∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V),
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
    let Φ : ℕ → ℝ → ℝ := fun j η => (U j).1 (R j - η)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    let p : ℕ → ℝ → ℝ := fun j η =>
      Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
    ∀ d g : ℕ → ℝ → ℝ,
    (∀ j, ContDiffOn ℝ 2 (d j) (Icc L (T j)) ∧ ContDiffOn ℝ 2 (g j) (Icc L (T j))) →
    (∀ j η, η ∈ Icc L (T j) →
      derivWithin (derivWithin (d j) (Icc L (T j))) (Icc L (T j)) η =
          (p j η ^ 2 + (βs j : ℝ) * Φ j η ^ 2) * d j η ∧
      derivWithin (derivWithin (g j) (Icc L (T j))) (Icc L (T j)) η =
          (p j η ^ 2 + (βs j : ℝ) * Φ j η ^ 2) * g j η) →
    (∀ j, d j (T j) = FiniteWeber.model (p j) L (-1) 1 (T j) ∧
      derivWithin (d j) (Icc L (T j)) (T j) =
        derivWithin (FiniteWeber.model (p j) L (-1) 1) (Icc L (T j)) (T j) ∧
      derivWithin (g j) (Icc L (T j)) L * FiniteWeber.model (p j) L 1 (1 / 2) L =
        g j L * derivWithin (FiniteWeber.model (p j) L 1 (1 / 2)) (Icc L (T j)) L ∧
      d j L * derivWithin (g j) (Icc L (T j)) L - derivWithin (d j) (Icc L (T j)) L * g j L = 1) →
    ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ici L) → (∀ x ∈ Ici L, 0 < u x) →
      (∀ x ∈ Ici L, derivWithin (derivWithin u (Ici L)) (Ici L) x =
        ((interfaceOrbit β).2 (-x) ^ 2 - (β : ℝ) + (β : ℝ) * (interfaceOrbit β).1 (-x) ^ 2) * u x) →
      Tendsto (fun x => u x / FiniteWeber.model (fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))) L (-1) 1 x) atTop (𝓝 1) →
    let Ψ := fun j η => Real.sqrt (R j - η) * Φ j η
    let A := fun j => Ψ j L * derivWithin (g j) (Icc L (T j)) L -
      derivWithin (Ψ j) (Icc L (T j)) L * g j L
    let B := fun j => d j L * derivWithin (Ψ j) (Icc L (T j)) L -
      derivWithin (d j) (Icc L (T j)) L * Ψ j L
    Tendsto (fun j => d j L) atTop (𝓝 (u L)) ∧
    Tendsto (fun j => derivWithin (d j) (Icc L (T j)) L) atTop
      (𝓝 (derivWithin u (Ici L) L)) ∧
    Tendsto (fun j => (Real.sqrt (R j))⁻¹ * A j * d j L) atTop
      (𝓝 ((interfaceOrbit β).1 (-L))) ∧
    Tendsto (fun j => (Real.sqrt (R j))⁻¹ * A j) atTop
      (𝓝 ((interfaceOrbit β).1 (-L) / u L)) ∧
    Tendsto (fun j => (Real.sqrt (R j))⁻¹ * |B j| *
      (|g j L| + |derivWithin (g j) (Icc L (T j)) L|)) atTop (𝓝 0) ∧
    Tendsto (fun j => (Real.sqrt (R j))⁻¹ * Ψ j L) atTop
      (𝓝 ((interfaceOrbit β).1 (-L))) ∧
    Tendsto (fun j => (Real.sqrt (R j))⁻¹ * derivWithin (Ψ j) (Icc L (T j)) L) atTop
      (𝓝 (-deriv (interfaceOrbit β).1 (-L))) := by
  obtain ⟨L₁, hL₁, hframe⟩ := exists_cutoff_frame_jet_convergence J hJ hJord
  obtain ⟨L₂, _hL₂, hphysical⟩ := exists_cutoff_langer_endpoint_convergence J hJ hJord
  obtain ⟨L₃, _hL₃, hgrowing⟩ := exists_cutoff_growing_endpoint_suppression J hJ hJord
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), ?_⟩
  intro α L hL βs hβJ β hβJlim hβ n hn hninf U hU hmin
  dsimp only
  intro d g hC2 hODE hterminal u hu hupos huODE hunorm
  have hLone : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLtwo : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLthree : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hjets := hframe α L hLone βs hβJ β hβJlim hβ n hn hninf U hU hmin d g hC2 hODE
    (fun j => ⟨(hterminal j).1, (hterminal j).2.1, (hterminal j).2.2.2⟩)
    u hu hupos huODE hunorm
  have hΨ := hphysical α L hLtwo βs hβJ β hβ n hn hninf U hU hmin
  have hg := hgrowing α L hLthree βs hβJ β hβ n hn hninf U hU hmin d g hC2 hODE hterminal
  have hproj := EndpointProjectionLimit.projected_limits
    (fun j => inv_nonneg.mpr (Real.sqrt_nonneg _)) (hupos L le_rfl).ne'
    hjets.1 hΨ.1 hg (Filter.Eventually.of_forall (fun j =>
      EndpointProjectionLimit.wronskian_decomposition (hterminal j).2.2.2))
  exact ⟨hjets.1, hjets.2, hproj.1, hproj.2, hg, hΨ.1, hΨ.2⟩

end GiantVortex.RadialFiniteWeber
end
