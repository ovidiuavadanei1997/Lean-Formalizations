module

public import GiantVortex.RadialWeberDefectConvergence
public import GiantVortex.WeberMovingDefectRestriction
public import GiantVortex.RadialFiniteWeberLocalizedTail

/-! The actual defect on the original moving terminal window converges
on every fixed subwindow. The common cutoff precedes the coupling sequence,
degree sequence and every family of full radial minimizers. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_moving_defect_convergence
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
    ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L → ∀ M : ℝ, L < M →
    ∀ βs : ℕ → Ioo (0 : ℝ) 4, (∀ j, βs j ∈ J) →
    ∀ β : Ioo (0 : ℝ) 4, Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)) →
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
    let q : ℝ → ℝ := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
    TendstoUniformlyOn
      (fun j η => (βs j : ℝ) * Φ j η ^ 2 -
        (3 / 4 : ℝ) * (derivWithin (p j) (Icc L (T j)) η) ^ 2 / (p j η) ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin (p j) (Icc L (T j))) (Icc L (T j)) η / p j η)
      (fun η => (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
        (3 / 4 : ℝ) * (derivWithin q (Ici L) η) ^ 2 / (q η) ^ 2 +
        (1 / 2 : ℝ) * derivWithin (derivWithin q (Ici L)) (Ici L) η / q η)
      atTop (Icc L M) := by
  obtain ⟨Lstar, _hLstar, C, _hC, htail⟩ := exists_uniform_localized_defect_tail J hJ hJord
  refine ⟨max 2 Lstar, le_max_left _ _, ?_⟩
  intro α L hL M hLM βs hβJ β hβ n hn hninf U hU hmin
  dsimp only
  obtain ⟨N, _hN, hdata⟩ := htail α L ((le_max_right _ _).trans hL) M hLM.le
  apply WeberSymbolConvergence.moving_defect_of_fixed hLM
  · filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
    have hd := hdata (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)
    exact ⟨hd.1.le, hd.2.2.1⟩
  · exact tendstoUniformlyOn_canonical_defect J hJ βs hβJ β hβ n hn hninf U hU hmin
      L ((le_max_left _ _).trans hL) M hLM

end GiantVortex.RadialFiniteWeber
end
