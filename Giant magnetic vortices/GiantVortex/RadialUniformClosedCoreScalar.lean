module

public import GiantVortex.RadialUniformFullCoreScalar
public import GiantVortex.RadialScalarClosedCore
public import GiantVortex.NonnegativeSeparateSuprema
public import GiantVortex.RadialMinimizerOriginJets
public import GiantVortex.SublinearQuarterWindows
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar half of the closed-core estimate with separate physical-ray suprema. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem uniform_closed_core_scalar_bound
    (J : Set (Ioi (0 : ℝ))) (hJ : IsCompact J) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        U.1 0 = 0 →
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        ∀ M ∈ Icc L₀ (R ^ (α : ℝ)),
          sSup (U.1 '' Icc 0 (R - M)) +
              sSup ((fun r => |derivWithin U.1 (Ici 0) r| / (1 + R - r)) ''
                Icc 0 (R - M)) ≤ C * Real.exp (-c * M ^ 2) := by
  obtain ⟨b, hb, hβb⟩ := hJ.exists_forall_le' continuous_subtype_val.continuousOn (fun β _ => β.property)
  obtain ⟨B0, hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ β ∈ J, (β : ℝ) ≤ B := fun β hβ => (hB0 ⟨β, hβ, rfl⟩).trans (le_max_right _ _)
  obtain ⟨L, hL, c, hc, S, hS, N0, hN0, hcore⟩ := exists_uniform_full_core_scalar_bounds_le b hb B hB
  obtain ⟨cR, hcR, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨L, hL0, c, hc, 2 * S, mul_pos (by norm_num) hS, ?_⟩
  intro α
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_quarter_core_window (α : ℝ) L (4 * L) α.property.1 α.property.2)
  let T0 : ℝ := max 4 T
  have hT0 : 0 < T0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (T0 ^ 2 / cR)
  refine ⟨max N0 N1, by omega, ?_⟩
  intro β hβ n hn U hU hmin hφ0
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := by omega
  let R := radialMagneticRadius hn2 β.property hU hmin
  have hR := (radialMagneticRadius_characterization hn2 β.property hU hmin R).mpr rfl
  have hscale := hlower n hn2 β β.property (hβB β hβ) U hU hmin R hR.1 hR.2
  have hnlarge : T0 ^ 2 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast (le_max_right N0 N1).trans hn)
  have hprod := (div_le_iff₀ hcR).mp hnlarge
  have hTR : T0 ≤ R := (sq_le_sq₀ hT0.le hR.1.le).mp (by nlinarith only [hprod, hscale])
  obtain ⟨_hRL, _hR4, hquarter, _hLα⟩ := hT R ((le_max_right 4 T).trans hTR)
  have hcoreR := hcore n hn0 β (hβb β hβ) (hβB β hβ) U hU hmin R hR.1 hR.2
  have hj := RadialOrigin.scalar_hasDerivWithinAt_zero_of_minimum (by omega : 3 ≤ n) β.property hU hmin hφ0
  change ∀ M ∈ Icc L (R ^ (α : ℝ)), sSup (U.1 '' Icc 0 (R - M)) + sSup ((fun r => |derivWithin U.1 (Ici 0) r| / (1 + R - r)) '' Icc 0 (R - M)) ≤ (2 * S) * Real.exp (-c * M ^ 2)
  intro M hM
  have hM0 : 0 < M := hL0.trans_le hM.1
  have hMQ : M ≤ R / 4 := hM.2.trans hquarter
  have hRM : 0 < R - M := by linarith only [hR.1, hMQ]
  have hclosed := scalar_closed_core_bound_of_right_jet hφ0 hj (mul_nonneg hS.le (Real.exp_pos (-c * M ^ 2)).le) (hcoreR.2 M ⟨hM.1, hMQ⟩)
  have hnonneg : ∀ r ∈ Icc (0 : ℝ) (R - M), 0 ≤ U.1 r := fun r hr => (eq_or_lt_of_le hr.1).elim (fun h => ((congrArg U.1 h.symm).trans hφ0).ge) (fun h => (hU.2.2.2.1 r h).1)
  have hderivnonneg : ∀ r ∈ Icc (0 : ℝ) (R - M), 0 ≤ |derivWithin U.1 (Ici 0) r| / (1 + R - r) := fun r hr => div_nonneg (abs_nonneg _) (by linarith only [hr.2, hM0])
  have himages := ClosedRay.separate_suprema_le_of_pointwise_sum (show (Icc (0 : ℝ) (R - M)).Nonempty from ⟨0, ⟨le_rfl, hRM.le⟩⟩) hnonneg hderivnonneg hclosed
  simpa only [mul_assoc] using himages.2.2.2.2

end GiantVortex.RadialCore
end
