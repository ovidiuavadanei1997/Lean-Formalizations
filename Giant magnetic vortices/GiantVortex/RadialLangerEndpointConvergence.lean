module

public import GiantVortex.RadialInwardC2Convergence
public import GiantVortex.RadialFiniteWeberLocalizedTail
public import GiantVortex.RadialRecessiveSolution
public import GiantVortex.LangerEndpointScaling
import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.NormNum

/-! The physical normalized Langer endpoint jets converge to the canonical
inward interface jets, on the original moving finite interval. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_langer_endpoint_convergence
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
    let Ψ : ℕ → ℝ → ℝ := fun j η => Real.sqrt (R j - η) * (U j).1 (R j - η)
    Tendsto (fun j => (Real.sqrt (R j))⁻¹ * Ψ j L) atTop (𝓝 ((interfaceOrbit β).1 (-L))) ∧
      Tendsto (fun j => (Real.sqrt (R j))⁻¹ * derivWithin (Ψ j) (Icc L (T j)) L) atTop
        (𝓝 (-deriv (interfaceOrbit β).1 (-L))) := by
  obtain ⟨Lstar, _hLstar, C, _hC, htail⟩ := exists_uniform_localized_defect_tail J hJ hJord
  refine ⟨max 2 Lstar, le_max_left _ _, ?_⟩
  intro α L hL βs hβJ β hβ n hn hninf U hU hmin
  dsimp only
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hR : ∀ j, 0 < R j := fun j =>
    ((radialMagneticRadius_characterization (hn j) (βs j).property.1 (hU j) (hmin j) (R j)).mpr rfl).1
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf
      (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
      (fun j => (βs j).property.2.le) U hU hmin
  have hφ := (RadialCompactness.tendstoUniformlyOn_inward_canonical_jets J hJ βs hβJ β hβ
    n hn hninf U hU hmin L (zero_le_two.trans hL2) L 0 (by norm_num)).1.tendsto_at ⟨le_rfl, le_rfl⟩
  have hφp := (RadialCompactness.tendstoUniformlyOn_inward_canonical_jets J hJ βs hβJ β hβ
    n hn hninf U hU hmin L (zero_le_two.trans hL2) L 1 (by norm_num)).1.tendsto_at ⟨le_rfl, le_rfl⟩
  simp only [iteratedDeriv_zero] at hφ
  simp only [iteratedDeriv_one, deriv_comp_neg] at hφp
  have hscaled := LangerEndpointScaling.normalized_jets_tendsto hR hRinf L hφ hφp
  refine ⟨hscaled.1, hscaled.2.congr' ?_⟩
  obtain ⟨N, _hN, hactual⟩ := htail α L ((le_max_right _ _).trans hL) (L + 1) (lt_add_one L).le
  filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
  obtain ⟨hMT, hTR, _hp, _hΦ, hpos, _ht⟩ := hactual (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)
  have hLT : L < T j := (lt_add_one L).trans hMT
  have hjet := inward_langer_closed_of_minimum ((by norm_num : 1 ≤ (2 : ℕ)).trans (hn j))
    (hU j) (hmin j) hLT hTR hpos
  exact congrArg (fun z : ℝ => (Real.sqrt (R j))⁻¹ * z) (hjet.2 L ⟨le_rfl, hLT.le⟩).2.symm

end GiantVortex.RadialFiniteWeber
end
