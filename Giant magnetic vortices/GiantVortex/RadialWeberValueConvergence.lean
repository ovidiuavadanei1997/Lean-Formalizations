module

public import GiantVortex.RadialWeberFactorConvergence
public import GiantVortex.FiniteWeberModelEndpoint

/-! The actual endpoint value limit for arbitrary intrinsic finite frames,
obtained from the produced normalized-factor convergence. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_frame_value_convergence (J : Set (Ioo (0 : ℝ) 4))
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
    let q := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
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
      d j L * derivWithin (g j) (Icc L (T j)) L - derivWithin (d j) (Icc L (T j)) L * g j L = 1) →
    ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ici L) → (∀ x ∈ Ici L, 0 < u x) →
      (∀ x ∈ Ici L, derivWithin (derivWithin u (Ici L)) (Ici L) x =
        ((interfaceOrbit β).2 (-x) ^ 2 - (β : ℝ) + (β : ℝ) * (interfaceOrbit β).1 (-x) ^ 2) * u x) →
      Tendsto (fun x => u x / FiniteWeber.model q L (-1) 1 x) atTop (𝓝 1) →
      Tendsto (fun j => d j L) atTop (𝓝 (u L)) := by
  obtain ⟨L₀, hL₀, hfactor⟩ := exists_cutoff_frame_factor_convergence J hJ hJord
  refine ⟨L₀, hL₀, ?_⟩
  intro α L hL βs hβJ β hβJlim hβ n hn hninf U hU hmin
  dsimp only
  intro d g hC2 hODE hterminal u hu hupos huODE hunorm
  have hL2 : 2 ≤ L := hL₀.trans hL
  have hf := hfactor α L hL βs hβJ β hβJlim hβ n hn hninf U hU hmin
    d g hC2 hODE hterminal u hu hupos huODE hunorm L
  have hp := tendstoUniformlyOn_canonical_momentum J hJ βs hβJ β hβ n hn hninf U hU hmin
    L (zero_le_two.trans hL2) L
  exact FiniteWeber.value_tendsto_of_factor (hp.tendsto_at ⟨le_rfl, le_rfl⟩)
    ((InterfaceWKB.limiting_momentum_properties β hL2).2 L le_rfl).1
    (hf.tendsto_at ⟨le_rfl, le_rfl⟩)

end GiantVortex.RadialFiniteWeber
end
