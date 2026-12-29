module

public import GiantVortex.RadialMagneticClosedCore
public import GiantVortex.Frozen.CoreClearingOutV1
public import GiantVortex.RadialBoundedCouplingEnergy
public import GiantVortex.SublinearGaussianWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The full magnetic half of the closed-core estimate, with common constants
before the sublinear exponent and the full positive compact coupling scope. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

/-- Sharp endpoint bounds extend to the two separate closed-core magnetic
suprema by the produced Volterra monotonicity and genuine origin jet. -/
theorem uniform_closed_core_magnetic_bound
    (J : Set (Ioi (0 : ℝ))) (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        U.2 0 = 1 →
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        ∀ M ∈ Icc L₀ (R ^ (α : ℝ)),
          sSup ((fun r => |q r|) '' Icc 0 (R - M)) +
              R * sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 (R - M)) ≤
            C * Real.exp (-c * M ^ 2) := by
  obtain ⟨L, hL, c, hc, C, hC, hsharp⟩ := core_clearing_out J hJ hJo
  obtain ⟨B0, hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ β ∈ J, (β : ℝ) ≤ B := fun β hβ => (hB0 ⟨β, hβ, rfl⟩).trans (le_max_right _ _)
  obtain ⟨cR, hcR, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  refine ⟨L, hL, c, hc, 2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro α
  obtain ⟨N0, hN0, hb⟩ := hsharp α
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_sublinear_window (α : ℝ) L α.property.1 α.property.2)
  let T0 : ℝ := max 2 T
  have hT0 : 0 < T0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (T0 ^ 2 / cR)
  refine ⟨max N0 N1, by omega, ?_⟩
  intro β hβ n hn U hU hmin ha0
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hN0.trans hn0
  let R := radialMagneticRadius hn2 β.property hU hmin
  let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
  have hR := (radialMagneticRadius_characterization hn2 β.property hU hmin R).mpr rfl
  have hscale := hlower n hn2 β β.property (hβB β hβ) U hU hmin R hR.1 hR.2
  have hnlarge : T0 ^ 2 / cR ≤ (n : ℝ) := hN1.trans (by exact_mod_cast (le_max_right N0 N1).trans hn)
  have hprod := (div_le_iff₀ hcR).mp hnlarge
  have hTR : T0 ≤ R := (sq_le_sq₀ hT0.le hR.1.le).mp (by nlinarith only [hprod, hscale])
  obtain ⟨hR2, hhalf, _, _⟩ := hT R ((le_max_right 2 T).trans hTR)
  change ∀ M ∈ Icc L (R ^ (α : ℝ)), sSup ((fun r => |q r|) '' Icc 0 (R - M)) + R * sSup ((fun r => |derivWithin q (Ici 0) r|) '' Icc 0 (R - M)) ≤ (2 * C) * Real.exp (-c * M ^ 2)
  intro M hM
  have hM0 : 0 < M := hL.trans_le hM.1
  have hRM : 0 < R - M := by linarith only [hR.1, hM.2.trans hhalf]
  have hpoint := hb β hβ n hn0 U hU hmin M hM
  have hs := magnetic_remainder_closed_suprema_of_minimum hn2 β.property hU hmin ha0 (R - M) hRM.le
  have hden : 1 ≤ R * (1 + M) := by nlinarith only [hR2, mul_nonneg hR.1.le hM0.le]
  have hqbound : q (R - M) ≤ C * Real.exp (-c * M ^ 2) := hpoint.2.2.1.trans (div_le_self (mul_nonneg hC.le (Real.exp_pos _).le) hden)
  have hderiv : R * deriv q (R - M) ≤ C * Real.exp (-c * M ^ 2) := (mul_le_mul_of_nonneg_left (le_abs_self (deriv q (R - M))) hR.1.le).trans (by simpa only [mul_comm] using (le_div_iff₀ hR.1).mp hpoint.2.2.2.1)
  have hdwithin : derivWithin q (Ici 0) (R - M) = deriv q (R - M) := derivWithin_of_mem_nhds (Ici_mem_nhds hRM)
  rw [hs.2.2.2.2.1, hs.2.2.2.2.2, hdwithin]
  nlinarith only [hqbound, hderiv]

end GiantVortex.RadialCore
end
