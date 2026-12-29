module

public import GiantVortex.RadialProjectionSequenceLimits
public import GiantVortex.CompactDegreeUniformity
public import GiantVortex.FiniteWeberModelNormalization
public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1

/-! Uniformity in the compact coupling interval for all seven endpoint
errors. All degree sequences remain inside the supplied minimizer and frame
families; no early-degree replacement or convergence premise is introduced. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_uniform_projection_errors (J : Set (Ioo (0 : ℝ) 4))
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
    ∀ αhat : Ioo (0 : ℝ) 1, ∀ N : ℕ, ∀ hN : 2 ≤ N,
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
    ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
          |d β n L - d_lim β L| +
          |derivWithin (d β n) (I β n) L - derivWithin (d_lim β) (Ici L) L| +
          |(Real.sqrt (R β n))⁻¹ * A β n * d β n L - A_lim β * d_lim β L| +
          |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| +
          (Real.sqrt (R β n))⁻¹ * |B β n| *
            (|g β n L| + |derivWithin (g β n) (I β n) L|) +
          |(Real.sqrt (R β n))⁻¹ * Ψ β n L - (interfaceOrbit β.1).1 (-L)| +
          |(Real.sqrt (R β n))⁻¹ * derivWithin (Ψ β n) (I β n) L +
            deriv (interfaceOrbit β.1).1 (-L)| < ε := by
  obtain ⟨L₀, hL₀, hsequence⟩ := exists_cutoff_projection_sequence_limits J hJ hJord
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL d_lim hlim hdc hdpc
  dsimp only
  intro αhat N hN U hU hmin d g hC2 hODE hterminal
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hφc : Continuous (fun β : J => (interfaceOrbit β.1).1 (-L)) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ.closure).comp
      (continuous_id.prodMk continuous_const)
  have hφpc : Continuous (fun β : J => deriv (interfaceOrbit β.1).1 (-L)) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_velocity_joint_continuous J hJ.closure).comp
      (continuous_id.prodMk continuous_const)
  have hac := hφc.div hdc (fun β => ((hlim β).2.1 L le_rfl).ne')
  apply CompactDegreeUniformity.exists_uniform_cutoff
  intro βs β hβs ns hninf
  have hβreal : Tendsto (fun j => ((βs j).1 : ℝ)) atTop (𝓝 (β.1 : ℝ)) :=
    ((show Continuous (fun b : J => (b.1 : ℝ)) from
      continuous_subtype_val.comp continuous_subtype_val).tendsto β).comp hβs
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hsequence αhat L hL
    (fun j => (βs j).1) (fun j => (βs j).property) β.1 β.property hβreal
    (fun j => (ns j : ℕ)) (fun j => hN.trans (ns j).property) hninf
    (fun j => U (βs j) (ns j)) (fun j => hU (βs j) (ns j))
    (fun j => hmin (βs j) (ns j))
    (fun j => d (βs j) (ns j)) (fun j => g (βs j) (ns j))
    (fun j => hC2 (βs j) (ns j)) (fun j => hODE (βs j) (ns j))
    (fun j => by
      simpa only [FiniteWeber.recessive_model_eq, FiniteWeber.growing_model_eq]
        using hterminal (βs j) (ns j))
    (d_lim β) (hlim β).1 (hlim β).2.1 (hlim β).2.2.1 (hlim β).2.2.2
  have hdlim := (hdc.tendsto β).comp hβs
  have hdplim := (hdpc.tendsto β).comp hβs
  have halim := (hac.tendsto β).comp hβs
  have hφlim := (hφc.tendsto β).comp hβs
  have hφplim := (hφpc.tendsto β).comp hβs
  have hprod := halim.mul hdlim
  simp only [Pi.div_apply, Function.comp_apply] at halim hprod
  rw [div_mul_cancel₀ _ ((hlim β).2.1 L le_rfl).ne'] at hprod
  have ht := ((((((h₁.sub hdlim).abs.add (h₂.sub hdplim).abs).add
    (h₃.sub hprod).abs).add (h₄.sub halim).abs).add h₅).add
    (h₆.sub hφlim).abs).add (h₇.add hφplim).abs
  simpa only [Function.comp_def, Pi.div_apply, sub_self, abs_zero, zero_add, add_zero,
    neg_add_cancel] using ht

end GiantVortex.RadialFiniteWeber
end
