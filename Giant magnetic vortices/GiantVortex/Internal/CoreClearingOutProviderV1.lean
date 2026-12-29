module

public import GiantVortex.RadialUniformCoreJets
public import GiantVortex.SublinearQuarterWindows
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Lemma 4.3 on the canonical magnetic radius, with joint uniform constants. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.Internal

theorem core_clearing_out_v1 :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let Φ : ℝ → ℝ := fun η => U.1 (R - η)
        let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        let b : ℝ := 2 * (n : ℝ) / R ^ 2
        ∀ η ∈ Icc L₀ (R ^ (α : ℝ)),
          Φ η + |deriv Φ η| / (1 + η) ≤ C * Real.exp (-c * η ^ 2) ∧
          0 ≤ q (R - η) ∧
          q (R - η) ≤ C * Real.exp (-c * η ^ 2) / (R * (1 + η)) ∧
          |deriv q (R - η)| ≤ C * Real.exp (-c * η ^ 2) / R ∧
          |Γ η - b * η| ≤ C * (η ^ 2 / R + Real.exp (-c * η ^ 2) / (1 + η)) ∧
          |deriv Γ η - b| ≤ C * (η / R + Real.exp (-c * η ^ 2)) ∧
          |deriv (deriv Γ) η| ≤
            C * (1 / R + η / R ^ 2 + (1 + η) * Real.exp (-c * η ^ 2)) := by
  intro J hJ _hJord
  obtain ⟨b, hb, hβb⟩ := hJ.exists_forall_le' continuous_subtype_val.continuousOn (fun β _ => β.property)
  obtain ⟨B0, hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ β ∈ J, (β : ℝ) ≤ B := by
    intro β hβ
    exact (hB0 ⟨β, hβ, rfl⟩).trans (le_max_right _ _)
  obtain ⟨L, hL, c, hc, C, hC, N0, hN0, hcore⟩ := RadialCore.exists_uniform_core_jet_bounds_le b hb B hB
  obtain ⟨cR, hcR, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  refine ⟨L, hL, c, hc, C, hC, ?_⟩
  intro α
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (RadialCore.eventually_quarter_core_window (α : ℝ) L (4 * L) α.property.1 α.property.2)
  let T0 : ℝ := max 4 T
  have hT0 : 0 < T0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (T0 ^ 2 / cR)
  refine ⟨max N0 N1, by omega, ?_⟩
  intro β hβ n hn U hU hmin
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := by omega
  let R := radialMagneticRadius hn2 β.property hU hmin
  have hR := (radialMagneticRadius_characterization hn2 β.property hU hmin R).mpr rfl
  have hscale := hlower n hn2 β β.property (hβB β hβ) U hU hmin R hR.1 hR.2
  have hnlarge : T0 ^ 2 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast (le_max_right N0 N1).trans hn)
  have hprod := (div_le_iff₀ hcR).mp hnlarge
  have hTR : T0 ≤ R := (sq_le_sq₀ hT0.le hR.1.le).mp (by nlinarith only [hprod,hscale])
  obtain ⟨_hRL, _hR4, hquarter, _hLα⟩ := hT R ((le_max_right 4 T).trans hTR)
  have hbounds := hcore n hn0 β (hβb β hβ) (hβB β hβ) U hU hmin R hR.1 hR.2
  dsimp only
  intro η hη
  exact hbounds η ⟨hη.1, hη.2.trans hquarter⟩

end GiantVortex.Internal
end
