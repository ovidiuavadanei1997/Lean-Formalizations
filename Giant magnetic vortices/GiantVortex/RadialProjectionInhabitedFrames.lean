module

public import GiantVortex.RadialProjectionUniformErrors
public import GiantVortex.RadialRecessiveFiniteBounds
public import GiantVortex.Frozen.FiniteWeberFrameV1

/-! One common degree threshold supplies actual finite frames and the
universal finite projection conclusion together, without early-degree extensions. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_inhabited_projection (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ d_lim : J → ℝ → ℝ,
    (∀ β : J, ContDiffOn ℝ 2 (d_lim β) (Ici L) ∧
      (∀ x ∈ Ici L, 0 < d_lim β x) ∧
      (∀ x ∈ Ici L, derivWithin (derivWithin (d_lim β) (Ici L)) (Ici L) x =
        ((interfaceOrbit β.1).2 (-x) ^ 2 - (β.1 : ℝ) +
          (β.1 : ℝ) * (interfaceOrbit β.1).1 (-x) ^ 2) * d_lim β x) ∧
      Tendsto (fun x => d_lim β x / FiniteWeber.model
        (fun η => Real.sqrt ((interfaceOrbit β.1).2 (-η) ^ 2 - (β.1 : ℝ))) L (-1) 1 x)
        atTop (𝓝 1)) →
    Continuous (fun β : J => d_lim β L) →
    Continuous (fun β : J => derivWithin (d_lim β) (Ici L) L) →
    let A_lim : J → ℝ := fun β => (interfaceOrbit β.1).1 (-L) / d_lim β L
    ∀ αhat : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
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
        (∃ d g : J → Ici N → ℝ → ℝ,
        (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧
          ContDiffOn ℝ 2 (g β n) (I β n)) ∧
        (∀ (β : J) (n : Ici N) η, η ∈ I β n →
          derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
              (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
          derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
              (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) ∧
        (∀ (β : J) (n : Ici N),
          d β n (T β n) = D β n (T β n) ∧
          derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
          derivWithin (g β n) (I β n) L * G β n L =
              g β n L * derivWithin (G β n) (I β n) L ∧
          d β n L * derivWithin (g β n) (I β n) L -
              derivWithin (d β n) (I β n) L * g β n L = 1)) ∧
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
  classical
  obtain ⟨L₁, hL₁, huniform⟩ := exists_cutoff_uniform_projection_errors J hJ hJord
  obtain ⟨L₂, _hL₂, _C, _hC, hframe⟩ := finite_weber_frame J hJ hJord
  obtain ⟨L₃, _hL₃, _c, _hc, _K, _hK, hfinite⟩ := exists_recessive_finite_bounds J hJ hJord
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL d_lim hlim hdc hdpc
  dsimp only
  intro αhat
  have hLone : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLtwo : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLthree : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨Nf, hNf, hframe⟩ := hframe αhat L hLtwo
  obtain ⟨Nb, _hNb, hfinite⟩ := hfinite αhat L hLthree
  let N := max Nf Nb
  have hN : 2 ≤ N := hNf.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro U hU hmin
  have hframes := fun (β : J) (n : Ici N) =>
    hframe β.1 β.property n ((le_max_left _ _).trans n.property) (U β n) (hU β n) (hmin β n)
  choose d₀ g₀ ed eg hdata using (fun (β : J) (n : Ici N) => (hframes β n).2.2.2)
  refine ⟨⟨d₀, g₀, ?_, ?_, ?_⟩, ?_⟩
  · exact fun β n => ⟨(hdata β n).1, (hdata β n).2.1⟩
  · intro β n η hη
    have hp := (hdata β n).2.2.2.2.1 η hη
    exact ⟨hp.1, hp.2.1⟩
  · intro β n
    exact ⟨(hdata β n).2.2.2.2.2.1, (hdata β n).2.2.2.2.2.2.1,
      (hdata β n).2.2.2.2.2.2.2.1,
      ((hdata β n).2.2.2.2.1 L ⟨le_rfl, (hframes β n).1.le⟩).2.2.1⟩
  intro d g hC2 hODE hterminal
  constructor
  · intro β n
    have hf := hfinite β.1 β.property n ((le_max_right _ _).trans n.property)
      (U β n) (hU β n) (hmin β n) (d β n) (g β n)
      (hC2 β n).1 (hC2 β n).2 (hODE β n) (hterminal β n)
    exact ⟨hf.1, hf.2.1, fun η hη => (hf.2.2.2.1 η hη).2.2.2.2.1⟩
  · exact huniform L hLone d_lim hlim hdc hdpc αhat N hN U hU hmin d g hC2 hODE hterminal

end GiantVortex.RadialFiniteWeber
end
