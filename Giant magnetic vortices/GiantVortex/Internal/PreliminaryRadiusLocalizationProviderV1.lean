module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.InterfaceParameterWindow
import GiantVortex.RadialUniformVirialData
import GiantVortex.RadialVirialResidualEstimate
import GiantVortex.RadialVirialLinearError
import GiantVortex.RadialVirialRadiusDistance
import GiantVortex.RadialSlopeFromRadiusError
import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open Set Filter MeasureTheory
namespace GiantVortex.Internal

theorem preliminary_radius_localization_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let R₀ := Real.sqrt 2 * (β : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (n : ℝ)
        |R - R₀| ≤ C ∧ |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| ≤ C / R :=
by
  intro J hJ _hconn
  obtain ⟨b, _, hb, _, _, hβlo⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨L, hL, K, hK, A, hA, c, hc, D, hD, C, hC, rate, hrate, Nv, hNv, hv⟩ :=
    RadialLocalization.exists_uniform_virial_data J hJ
  let G : ℝ := ∫ t in Ici L, Real.exp (-c * t ^ 2)
  have hG : 0 ≤ G := by
    simpa only [pow_zero, one_mul] using RadialCore.gaussian_moment_nonneg 0 c hL.le
  let E : ℝ := D + 4 * A * G + 2 * (D ^ 2 + 2) * (K + L) +
    9 * C ^ 2 * (1 / rate + 1 / (2 * rate) ^ 2) + 2 * L
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hE : 0 < E := by dsimp only [E]; positivity
  let D₀ : ℝ := 4 * E / b
  have hD₀ : 0 < D₀ := by dsimp only [D₀]; positivity
  obtain ⟨Nr, _hNr, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (eventually_ge_atTop D₀)
  refine ⟨6 * D₀, by positivity, max Nv Nr, hNv.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R R₀
  have hnv : Nv ≤ n := (le_max_left _ _).trans hn
  have hnr : Nr ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hNv.trans hnv
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2)
  have hbβ := hβlo β (subset_closure hβ)
  have hchar := (radialMagneticRadius_characterization hn2 β.property.1 hU hmin R).mpr rfl
  obtain ⟨hR1, hLR, hKR, hgauss, hd, hbridge, hmag, hscalar⟩ := hv β hβ n hnv U hU hmin
  have hR0 : 0 < R := hchar.1
  have hDR : D₀ ≤ R := hr β hβ n hnr U hU hmin
  have hres := RadialLocalization.virial_residual_of_core_and_exterior hn2 β hU hmin
    hL hLR hK0 hA.le hc hD.le hC.le hrate hchar.2 hgauss hd hbridge hmag hscalar
  have hlin := RadialLocalization.virial_error_le_linear (C := C) β.property.2.le hR1 hL.le hK0 hKR
    hA.le hG hD.le hrate
  have hres' : |-((n : ℝ) ^ 2 / R ^ 2) + (β : ℝ) * R ^ 2 / 4| ≤ E * R := by
    have hh := hres.trans hlin
    change |(n : ℝ) ^ 2 / R ^ 2 - (β : ℝ) * R ^ 2 / 4| ≤ E * R at hh
    simpa only [neg_div, neg_add_eq_sub, abs_sub_comm] using hh
  have hdist := RadialLocalization.radius_distance_of_virial_residual hnpos β.property.1 hR0 hres'
  have hdist' : |R - R₀| ≤ D₀ := hdist.trans
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * E) hb hbβ)
  have hslope := RadialLocalization.slope_error_of_radius_error β.property.1 β.property.2.le hR0
    (RadialLocalization.reference_radius_pos β.property.1 hnpos)
    (RadialLocalization.reference_radius_sq β.property.1 hnpos.le) hD₀.le hDR hdist'
  exact ⟨hdist'.trans (by linarith only [hD₀]), hslope⟩

end GiantVortex.Internal
end
