module

public import GiantVortex.InterfaceWKBPhysicalTailEstimates
public import GiantVortex.InterfaceWKBContinuousSolution
public import GiantVortex.InterfaceWKBPhysicalAmplitude
public import GiantVortex.InterfaceWKBAmplitudeContinuity
public import GiantVortex.RadialProjectionInhabitedFrames

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.Internal

theorem left_weber_projection_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto
        (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
          (η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      (∀ (β : J) (η : ℝ), L₀ ≤ η →
        |(interfaceOrbit β.1).1 (-η) /
            (Ctail β * η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2)) - 1| ≤ C / η ^ 2 ∧
        |(-deriv (interfaceOrbit β.1).1 (-η)) / (interfaceOrbit β.1).1 (-η) -
          ((Real.sqrt (β.1 : ℝ) - 1) / (2 * η) - Real.sqrt (β.1 : ℝ) * η)| ≤
            C / η ^ 3) ∧
      ∀ L : ℝ, L₀ ≤ L →
      let p_lim : J → ℝ → ℝ := fun β η =>
        Real.sqrt ((interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ))
      let Q_lim : J → ℝ → ℝ := fun β η =>
        (interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ) +
          (β.1 : ℝ) * (interfaceOrbit β.1).1 (-η) ^ 2
      let D_lim : J → ℝ → ℝ := fun β η =>
        (Real.sqrt (p_lim β η))⁻¹ * Real.exp (-(∫ s in L..η, p_lim β s))
      ∃ d_lim : J → ℝ → ℝ,
        (∀ β : J,
          ContDiffOn ℝ 2 (d_lim β) (Ici L) ∧
          (∀ η ∈ Ici L,
            0 < p_lim β η ∧ 0 < d_lim β η ∧
            derivWithin (derivWithin (d_lim β) (Ici L)) (Ici L) η =
              Q_lim β η * d_lim β η) ∧
          Tendsto (fun η => d_lim β η / D_lim β η) atTop (𝓝 (1 : ℝ)) ∧
          (∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ici L) →
            (∀ η ∈ Ici L, derivWithin (derivWithin f (Ici L)) (Ici L) η =
              Q_lim β η * f η) →
            Tendsto (fun η => f η / D_lim β η) atTop (𝓝 (1 : ℝ)) →
            EqOn f (d_lim β) (Ici L))) ∧
        Continuous (fun β : J => d_lim β L) ∧
        Continuous (fun β : J => derivWithin (d_lim β) (Ici L) L) ∧
        let A_lim : J → ℝ := fun β => (interfaceOrbit β.1).1 (-L) / d_lim β L
        Continuous A_lim ∧
        (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ A_lim β) ∧
        (∀ (β : J) η, η ∈ Ici L →
          (interfaceOrbit β.1).1 (-η) = A_lim β * d_lim β η) ∧
        ∀ αhat : Ioo (0 : ℝ) 1,
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
        ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
        ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
          radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
        let R : J → Ici N → ℝ := fun β n =>
          radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
        let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
        let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
        let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
        let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
          (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
        let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
        let p : J → Ici N → ℝ → ℝ := fun β n η =>
          Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
        let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
        let D : J → Ici N → ℝ → ℝ := fun β n η =>
          (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
        let G : J → Ici N → ℝ → ℝ := fun β n η =>
          (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
        ∀ d g : J → Ici N → ℝ → ℝ,
        (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧
          ContDiffOn ℝ 2 (g β n) (I β n)) →
        (∀ (β : J) (n : Ici N) η, η ∈ I β n →
          derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
              (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
          derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
              (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
        (∀ (β : J) (n : Ici N),
          d β n (T β n) = D β n (T β n) ∧
          derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
          derivWithin (g β n) (I β n) L * G β n L =
              g β n L * derivWithin (G β n) (I β n) L ∧
          d β n L * derivWithin (g β n) (I β n) L -
              derivWithin (d β n) (I β n) L * g β n L = 1) →
        let A : J → Ici N → ℝ := fun β n =>
          Ψ β n L * derivWithin (g β n) (I β n) L -
            derivWithin (Ψ β n) (I β n) L * g β n L
        let B : J → Ici N → ℝ := fun β n =>
          d β n L * derivWithin (Ψ β n) (I β n) L -
            derivWithin (d β n) (I β n) L * Ψ β n L
        (∀ (β : J) (n : Ici N), L < T β n ∧ T β n < R β n ∧
          ∀ η ∈ I β n, Ψ β n η = A β n * d β n η + B β n * g β n η) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
          |d β n L - d_lim β L| +
          |derivWithin (d β n) (I β n) L - derivWithin (d_lim β) (Ici L) L| +
          |(Real.sqrt (R β n))⁻¹ * A β n * d β n L - A_lim β * d_lim β L| +
          |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| +
          (Real.sqrt (R β n))⁻¹ * |B β n| *
            (|g β n L| + |derivWithin (g β n) (I β n) L|) +
          |(Real.sqrt (R β n))⁻¹ * Ψ β n L - (interfaceOrbit β.1).1 (-L)| +
          |(Real.sqrt (R β n))⁻¹ * derivWithin (Ψ β n) (I β n) L +
            deriv (interfaceOrbit β.1).1 (-L)| < ε) := by
  intro J hJ hJord
  obtain ⟨Ctail, hct, hctlo, hctlim, L₁, hL₁, C, hC, htail⟩ :=
    InterfaceWKB.exists_uniform_physical_tail_estimates J hJ.closure
  obtain ⟨L₂, hL₂, hbranch⟩ := InterfaceWKB.exists_uniform_continuous_limiting_solution J hJ.closure
  obtain ⟨L₃, _hL₃, hfinite⟩ := RadialFiniteWeber.exists_cutoff_inhabited_projection J hJ hJord
  let L₀ := max L₁ (max L₂ L₃)
  have hcut₁ : L₁ ≤ L₀ := le_max_left _ _
  have hcut₂ : L₂ ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hcut₃ : L₃ ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Ctail, hct, hctlo, hctlim, L₀, zero_lt_one.trans_le (hL₁.trans hcut₁), C, hC,
    (fun β η hη => htail β η (hcut₁.trans hη)), ?_⟩
  intro L hL
  have hL2 : 2 ≤ L := hL₂.trans (hcut₂.trans hL)
  obtain ⟨d_lim, hdc, hdpc, hd⟩ := hbranch L (hcut₂.trans hL)
  have hdL : Continuous (fun β : J => d_lim β L) :=
    hdc.comp (continuous_id.prodMk (continuous_const (y := (⟨L, le_rfl⟩ : Ici L))))
  have hdpL : Continuous (fun β : J => derivWithin (d_lim β) (Ici L) L) :=
    hdpc.comp (continuous_id.prodMk (continuous_const (y := (⟨L, le_rfl⟩ : Ici L))))
  refine ⟨d_lim, ?_, hdL, hdpL, ?_⟩
  · intro β
    refine ⟨(hd β).1, ?_, ?_, ?_⟩
    · intro η hη
      exact ⟨((InterfaceWKB.limiting_momentum_properties β.1 hL2).2 η hη).1,
        (hd β).2.1 η hη, (hd β).2.2.1 η hη⟩
    · simpa only [FiniteWeber.recessive_model_eq] using (hd β).2.2.2.1
    · intro f hf hODE hnorm
      exact (hd β).2.2.2.2.2 f hf hODE (by
        simpa only [FiniteWeber.recessive_model_eq] using hnorm)
  obtain ⟨ha, _hdBounds, a, _A, ha0, _hA, habounds⟩ :=
    InterfaceWKB.endpoint_and_amplitude_bounds J hJ L d_lim hdL (fun β => (hd β).2.1 L le_rfl)
  refine ⟨ha, ⟨a, ha0, fun β => (habounds β).1⟩, ?_, ?_⟩
  · intro β η hη
    exact ((InterfaceWKB.actual_scalar_eq_amplitude_mul β.1 hL2 (d_lim β)
      (hd β).1 (hd β).2.1 (hd β).2.2.1 (hd β).2.2.2.1).2 η hη).1
  intro αhat
  obtain ⟨N, hN, hproject⟩ := hfinite L (hcut₃.trans hL) d_lim
    (fun β => ⟨(hd β).1, (hd β).2.1, (hd β).2.2.1, (hd β).2.2.2.1⟩) hdL hdpL αhat
  exact ⟨N, hN, fun U hU hmin => (hproject U hU hmin).2⟩

end GiantVortex.Internal
end
