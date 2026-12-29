module

public import GiantVortex.Frozen.PreliminaryRadiusLocalizationV1
public import GiantVortex.RadialUniformMagneticSlope
public import GiantVortex.RadialUniformRadiusEventually
public import GiantVortex.EmptyCoreWeberCoefficientBound
public import GiantVortex.LogarithmicWindowCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual doubled-window geometry and coefficient bounds, with constants before K and Clog. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarComparisonInputs

/-- Any fixed multiple of the logarithmic window divided by the radius tends to zero. -/
theorem linear_window_small (M Clog : ℝ) :
    ∀ᶠ R : ℝ in atTop, M * (1 + Clog * Real.sqrt (Real.log R)) / R ≤ 1 / 2 := by
  have ht := ((sqrt_log_pow_div_tendsto_zero 0).add
    ((sqrt_log_pow_div_tendsto_zero 1).const_mul Clog)).const_mul M
  filter_upwards [ht.eventually_lt_const (by simpa only [mul_zero, add_zero] using (show (0 : ℝ) < 1 / 2 by norm_num))] with R hR
  convert hR.le using 1
  ring

/-- Actual radii give doubled windows, coefficient accuracy, and any requested fixed smallness. -/
theorem exists_coefficient_windows (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 1 ≤ K → ∀ Clog : ℝ, 0 < Clog → ∀ M : ℝ,
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Λ := Clog * Real.sqrt (Real.log R)
        2 < R ∧ K < Λ ∧ 2 * Λ < R / 2 ∧ M * (1 + Λ) / R ≤ 1 / 2 ∧
        ∀ x ∈ Icc K (2 * Λ),
          |(((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - (β : ℝ) -
            1 / (4 * (R - x) ^ 2)) - ((β : ℝ) * x ^ 2 - β)| ≤ A / R * (1 + x) ^ 3 := by
  obtain ⟨A, hA, Na, _hNa, ha⟩ := preliminary_radius_localization J hJ hJo
  refine ⟨8 * A + 33, by positivity, fun K hK Clog hClog M => ?_⟩
  obtain ⟨Ns, _hNs, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ 1 zero_lt_one
  obtain ⟨Nr, hNr, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    ((logarithmic_window_eventually Clog K hClog).and (linear_window_small M Clog))
  refine ⟨max Nr (max Na Ns), hNr.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R Λ
  have hwindow := hr β hβ n ((le_max_left _ _).trans hn) U hU hmin
  have hν2 : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by simpa only [show (2 : ℝ) ^ 2 = 4 from by norm_num] using β.property.2.le⟩
  have hslope := hs ⟨β, hβ⟩ n
    (((le_max_right _ _).trans (le_max_right _ _)).trans hn) U hU hmin
  have hslope' : 2 * ((n : ℝ) / R ^ 2) - Real.sqrt (β : ℝ) < 1 :=
    by simpa only [mul_div_assoc] using (abs_lt.mp hslope).2
  have hq : (n : ℝ) / R ^ 2 ≤ 2 := by linarith only [hslope', hν2]
  have hsharp := (ha β hβ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) U hU hmin).2
  refine ⟨hwindow.1.1, hwindow.1.2.1, hwindow.1.2.2, hwindow.2, fun x hx => ?_⟩
  have he := EmptyCore.potential_weber_defect_bound (Nat.cast_nonneg n) hwindow.1.1.le
    (Real.sqrt_nonneg (β : ℝ)) hν2 hA.le ((zero_le_one.trans hK).trans hx.1)
    (hx.2.trans hwindow.1.2.2.le) hq hsharp
  simpa only [Real.sq_sqrt β.property.1.le, div_mul_eq_mul_div] using he

end GiantVortex.ActualScalarComparisonInputs
end
