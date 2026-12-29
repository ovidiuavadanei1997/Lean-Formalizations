module

public import GiantVortex.RadialWeberSymbolJetConvergence
public import GiantVortex.RadialFiniteWeberLocalizedTail
import Mathlib.Tactic.Linarith

/-! Actual momentum derivative convergence at the action base. Both the
original moving finite interval and the original limiting ray are retained. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_endpoint_momentum_jet_convergence
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
    ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
    ∀ βs : ℕ → Ioo (0 : ℝ) 4, (∀ j, βs j ∈ J) →
    ∀ β : Ioo (0 : ℝ) 4, Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)) →
    ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
    ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ),
    ∀ hU : (∀ j, RadialAdmissible (n j) (βs j) (U j)),
    ∀ hmin : (∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V),
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
    let p : ℕ → ℝ → ℝ := fun j η => Real.sqrt
      (((n j : ℝ) / (R j - η) * (U j).2 (R j - η)) ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
    let q := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
    Tendsto (fun j => derivWithin (p j) (Icc L (T j)) L) atTop
      (𝓝 (derivWithin q (Ici L) L)) := by
  obtain ⟨Lstar, _hLstar, C, _hC, htail⟩ := exists_uniform_localized_defect_tail J hJ hJord
  refine ⟨max 2 Lstar, le_max_left _ _, ?_⟩
  intro α L hL βs hβJ β hβ n hn hninf U hU hmin
  dsimp only
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
  let p : ℕ → ℝ → ℝ := fun j η => Real.sqrt
    (((n j : ℝ) / (R j - η) * (U j).2 (R j - η)) ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
  let q := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLM : L < L + 1 := lt_add_one L
  have ht := (tendstoUniformlyOn_canonical_symbol_jets J hJ βs hβJ β hβ n hn hninf U hU hmin
    L hL2 (L + 1) hLM).1.tendsto_at ⟨le_rfl, hLM.le⟩
  have hqjets := WithinJetRestriction.first_second_jets_restrict (f := q)
    (show Icc L (L + 1) ⊆ Ici L from fun _ hx => hx.1)
    (uniqueDiffOn_Icc hLM) (uniqueDiffOn_Ici L)
    (InterfaceWKB.limiting_momentum_properties β hL2).1 ⟨le_rfl, hLM.le⟩
  change Tendsto (fun j => derivWithin (p j) (Icc L (L + 1)) L) atTop
    (𝓝 (derivWithin q (Icc L (L + 1)) L)) at ht
  rw [hqjets.1] at ht
  apply ht.congr'
  obtain ⟨N, _hN, hdata⟩ := htail α L ((le_max_right _ _).trans hL) (L + 1) hLM.le
  filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
  have hd := hdata (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)
  exact (WithinJetRestriction.first_second_jets_restrict (f := p j)
    (Icc_subset_Icc le_rfl hd.1.le) (uniqueDiffOn_Icc hLM)
    (uniqueDiffOn_Icc (hLM.trans hd.1)) hd.2.2.1 ⟨le_rfl, hLM.le⟩).1

end GiantVortex.RadialFiniteWeber
end
