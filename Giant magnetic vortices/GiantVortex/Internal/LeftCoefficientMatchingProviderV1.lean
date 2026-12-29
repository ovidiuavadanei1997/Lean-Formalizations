module

public import GiantVortex.Frozen.LeftProjectionV1
public import GiantVortex.RadialMinimizerScalarZeroExtension
public import GiantVortex.LeftScalarFamilyConvergence
public import GiantVortex.InterfaceWKBLimitingCoefficient
public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.CoefficientNormalizationUniform
public import GiantVortex.FiniteWeberModelNormalization
import Mathlib.Tactic.Linarith

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.Internal

theorem left_coefficient_matching_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      (∀ (β : J) (n : ℕ) (hn : 2 ≤ n)
          (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n (β.1 : ℝ) U)
          (hmin : ∀ V, RadialAdmissible n (β.1 : ℝ) V →
            radialEnergy n (β.1 : ℝ) U ≤ radialEnergy n (β.1 : ℝ) V),
        let R := radialMagneticRadius hn β.1.property.1 hU hmin
        let F₀ : ℝ → ℝ := fun η => if η < R then U.1 (R - η) else 0
        let F₁ : ℝ → ℝ := fun η => if η < R then -deriv U.1 (R - η) else 0
        let F₂ : ℝ → ℝ := fun η => if η < R then deriv (deriv U.1) (R - η) else 0
        ∀ M : ℝ, 0 < M → ∃ z : IntervalH2 ℝ 0 M,
          z.val 0 =ᵐ[volume.restrict (Icc 0 M)] F₀ ∧
          z.val 1 =ᵐ[volume.restrict (Icc 0 M)] F₁ ∧
          z.val 2 =ᵐ[volume.restrict (Icc 0 M)] F₂) ∧
      ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      (∀ β : J, Tendsto
        (fun η : ℝ => (interfaceOrbit β.1).1 (-η) /
          (η ^ ((Real.sqrt (β.1 : ℝ) - 1) / 2) *
            Real.exp (-Real.sqrt (β.1 : ℝ) * η ^ 2 / 2))) atTop (𝓝 (Ctail β))) ∧
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L →
        (∀ (N : ℕ) (hN : 2 ≤ N)
            (U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ))
            (hU : ∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n))
            (hmin : ∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
              radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let F : J → Ici N → ℝ → ℝ := fun β n η =>
            if η < R β n then (U β n).1 (R β n - η) else 0
          let F₂ : J → Ici N → ℝ → ℝ := fun β n η =>
            if η < R β n then deriv (deriv (U β n).1) (R β n - η) else 0
          let V : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 + η ^ 2) * (F β n η - (interfaceOrbit β.1).1 (-η))
          let V₂ : J → Ici N → ℝ → ℝ := fun β n η =>
            F₂ β n η - deriv (deriv (interfaceOrbit β.1).1) (-η)
          (∀ (β : J) (n : Ici N),
            MemLp (V β n) 2 (volume.restrict (Ioi L)) ∧
            MemLp (V₂ β n) 2 (volume.restrict (Ioi L))) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            (eLpNorm (V β n) 2 (volume.restrict (Ioi L))).toReal +
              (eLpNorm (V₂ β n) 2 (volume.restrict (Ioi L))).toReal < ε)) ∧
        (∀ αhat : Ioo (0 : ℝ) (1 / 3),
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
          let b : J → Ici N → ℝ := fun β n => 2 * (n : ℕ) / R β n ^ 2
          let coefficient : J → Ici N → ℝ := fun β n =>
            (Real.sqrt (R β n))⁻¹ * A β n * (Real.sqrt (b β n))⁻¹ *
              Real.exp (b β n * L ^ 2 / 2) * L ^ (-(β.1 : ℝ) / (2 * b β n))
          (∀ (β : J) (n : Ici N), L < T β n ∧ T β n < R β n) ∧
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            |coefficient β n / Ctail β - 1| ≤ C / L ^ 2 + ε)) :=
by
  intro J hJ hJord
  refine ⟨fun β n hn U hU hmin =>
    RadialOrigin.scalar_zero_extension_intervalH2_of_minimum hn β.1.property.1 hU hmin, ?_⟩
  obtain ⟨Ctail, hct, hlo, htail, Lc, hLc, C, hC, hcoef⟩ :=
    InterfaceWKB.exists_uniform_limiting_coefficient_error J hJ.closure
  obtain ⟨_CtailP, _hctP, _hloP, _htailP, Lp, _hLp, _Cp, _hCp, _herrorP, hprojection⟩ :=
    left_weber_projection J hJ hJord
  refine ⟨Ctail, hct, hlo, htail, max Lc Lp,
    (by linarith only [hLc, le_max_left Lc Lp]), C, hC, ?_⟩
  intro L hL
  have hLcL : Lc ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := zero_lt_two.trans_le (hLc.trans hLcL)
  refine ⟨LeftScalarGraph.scalar_graph_convergence_of_minimizer_family J hJ
    (by linarith only [hLc.trans hLcL]), ?_⟩
  obtain ⟨dlim, hdlim, _hdcont, _hdprime, hAlim, _hAlower, _hfactor, hfinite⟩ :=
    hprojection L ((le_max_right _ _).trans hL)
  intro αhat
  obtain ⟨N, hN, hframes⟩ := hfinite
    ⟨αhat, αhat.property.1, αhat.property.2.trans (by norm_num)⟩
  refine ⟨N, hN, ?_⟩
  intro U hU hmin R T I Φ Γ Ψ p S D G d g hreg hode hterminal A b coefficient
  obtain ⟨hgeometry, herrors⟩ := hframes U hU hmin d g hreg hode hterminal
  refine ⟨fun β n => ⟨(hgeometry β n).1, (hgeometry β n).2.1⟩, ?_⟩
  let A₀ : J → ℝ := fun β => (interfaceOrbit β.1).1 (-L) / dlim β L
  let B : J → Ici N → ℝ := fun β n =>
    d β n L * derivWithin (Ψ β n) (I β n) L - derivWithin (d β n) (I β n) L * Ψ β n L
  change ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
    |d β n L - dlim β L| +
    |derivWithin (d β n) (I β n) L - derivWithin (dlim β) (Ici L) L| +
    |(Real.sqrt (R β n))⁻¹ * A β n * d β n L - A₀ β * dlim β L| +
    |(Real.sqrt (R β n))⁻¹ * A β n - A₀ β| +
    (Real.sqrt (R β n))⁻¹ * |B β n| * (|g β n L| + |derivWithin (g β n) (I β n) L|) +
    |(Real.sqrt (R β n))⁻¹ * Ψ β n L - (interfaceOrbit β.1).1 (-L)| +
    |(Real.sqrt (R β n))⁻¹ * derivWithin (Ψ β n) (I β n) L +
      deriv (interfaceOrbit β.1).1 (-L)| < ε at herrors
  have hAmplitude : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (β : J) (n : Ici N), M ≤ (n : ℕ) →
        |(Real.sqrt (R β n))⁻¹ * A β n - A₀ β| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := herrors ε hε
    refine ⟨M, ?_⟩
    intro β n hn
    have hnonneg : 0 ≤ (Real.sqrt (R β n))⁻¹ * |B β n| *
        (|g β n L| + |derivWithin (g β n) (I β n) L|) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith only [hM β n hn, hnonneg,
      abs_nonneg (d β n L - dlim β L),
      abs_nonneg (derivWithin (d β n) (I β n) L - derivWithin (dlim β) (Ici L) L),
      abs_nonneg ((Real.sqrt (R β n))⁻¹ * A β n * d β n L - A₀ β * dlim β L),
      abs_nonneg ((Real.sqrt (R β n))⁻¹ * Ψ β n L - (interfaceOrbit β.1).1 (-L)),
      abs_nonneg ((Real.sqrt (R β n))⁻¹ * derivWithin (Ψ β n) (I β n) L +
        deriv (interfaceOrbit β.1).1 (-L))]
  have hSlope : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (β : J) (n : Ici N), M ≤ (n : ℕ) → |b β n - Real.sqrt (β.1 : ℝ)| < ε := by
    intro ε hε
    obtain ⟨M, _hM, hsmall⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ ε hε
    exact ⟨M, fun β n hn => hsmall β n hn (U β n) (hU β n) (hmin β n)⟩
  have hct0 : ∀ β : J, Ctail β ≠ 0 :=
    hlo.elim (fun c hc β => (hc.1.trans_le (hc.2 β)).ne')
  have hnormalized := CoefficientNormalization.exists_uniform_normalization_cutoff J hJ hLpos
    (fun β n => (Real.sqrt (R β n))⁻¹ * A β n) b A₀ Ctail hAlim hct hct0 hAmplitude hSlope
  intro ε hε
  obtain ⟨M, hM⟩ := hnormalized ε hε
  refine ⟨M, ?_⟩
  intro β n hn
  have hbase : (interfaceOrbit β.1).1 (-L) = A₀ β * dlim β L := _hfactor β L le_rfl
  have hquot : (interfaceOrbit β.1).1 (-L) / dlim β L = A₀ β :=
    (congrArg (fun x : ℝ => x / dlim β L) hbase).trans
      (mul_div_cancel_right₀ _ (((hdlim β).2.1 L le_rfl).2.1.ne'))
  have hlimit := hcoef L hLcL β (dlim β) (hdlim β).1
    (fun η hη => ((hdlim β).2.1 η hη).2.2)
    (by simpa only [FiniteWeber.recessive_model_eq] using (hdlim β).2.2.1)
  rw [hquot] at hlimit
  exact (abs_sub_le (coefficient β n / Ctail β)
    (A₀ β * (Real.sqrt (Real.sqrt (β.1 : ℝ)))⁻¹ *
      Real.exp (Real.sqrt (β.1 : ℝ) * L ^ 2 / 2) *
      L ^ (-(β.1 : ℝ) / (2 * Real.sqrt (β.1 : ℝ))) / Ctail β) 1).trans
    ((add_le_add (hM β n hn).le hlimit).trans_eq (add_comm ε (C / L ^ 2)))

end GiantVortex.Internal
end
