module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

import GiantVortex.EmptyCoreUniformParameters
import GiantVortex.EmptyCorePotentialBounds
import GiantVortex.LogarithmicWindowGeometry
import GiantVortex.EmptyCoreHalfWindowPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open Set
namespace GiantVortex.Internal

/-- Joint coefficient and first/second derivative bounds on the actual logarithmic
window of every radial minimizer. All constants precede the individual data. -/
theorem regular_origin_window_coefficients_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ Clog₀ : ℝ, 0 < Clog₀ ∧ ∀ Clog : ℝ, Clog₀ ≤ Clog →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
          ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
            ∃ N : ℕ, ∃ hN : 2 ≤ N,
              ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
              ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V →
                radialEnergy n β U ≤ radialEnergy n β V),
                let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let Λ := Clog * Real.sqrt (Real.log R)
                let V₀ : ℝ → ℝ := fun η =>
                  ((n : ℝ) / (R - η) - n * (R - η) / R ^ 2) ^ 2 - (β : ℝ) -
                    1 / (4 * (R - η) ^ 2)
                K < Λ ∧ 2 * Λ < R - 1 ∧
                  ∀ η ∈ Icc K (2 * Λ),
                    c * (1 + η) ^ 2 ≤ V₀ η ∧ V₀ η ≤ C * (1 + η) ^ 2 ∧
                    |deriv V₀ η| ≤ C * (1 + η) ∧ |deriv (deriv V₀) η| ≤ C :=
by
  intro J hJ _hconn
  obtain ⟨m, hm, K₀, hK₀, hcore⟩ := EmptyCore.exists_uniform_core_parameters J hJ
  refine ⟨1, by norm_num, ?_⟩
  intro Clog hClog
  refine ⟨K₀, hK₀, ?_⟩
  intro K hK
  obtain ⟨Nc, hNc, hc⟩ := hcore K hK
  obtain ⟨Nr, _hNr, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (logarithmic_window_eventually Clog K (zero_lt_one.trans_le hClog))
  obtain ⟨Ns, _hNs, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ 1 zero_lt_one
  refine ⟨m ^ 2 / 8, by positivity, 1024, by norm_num,
    max Nc (max Nr Ns), hNc.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R Λ V₀
  have hnc : Nc ≤ n := (le_max_left _ _).trans hn
  have hnr : Nr ≤ n := ((le_max_left Nr Ns).trans (le_max_right Nc (max Nr Ns))).trans hn
  have hns : Ns ≤ n := ((le_max_right Nr Ns).trans (le_max_right Nc (max Nr Ns))).trans hn
  have hdata : K < R ∧ 1 ≤ K ∧ 4 ≤ m * K ∧ m ≤ (n : ℝ) / R ^ 2 := hc β hβ n hnc U hU hmin
  have hwindow : 2 < R ∧ K < Λ ∧ 2 * Λ < R / 2 := hr β hβ n hnr U hU hmin
  have hslope := hs ⟨β, hβ⟩ n hns U hU hmin
  change |2 * (n : ℝ) / R ^ 2 - Real.sqrt (β : ℝ)| < 1 at hslope
  have hsqrt : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by nlinarith only [β.property.2]⟩
  have hq : (n : ℝ) / R ^ 2 ≤ 2 := by
    have hh := (abs_lt.mp hslope).2
    rw [mul_div_assoc] at hh
    linarith only [hh, hsqrt]
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) (hNc.trans hnc))
  refine ⟨hwindow.2.1, by linarith only [hwindow.1, hwindow.2.2], ?_⟩
  intro η hη
  have hη0 : 0 ≤ η := zero_le_one.trans (hdata.2.1.trans hη.1)
  have hηR : η ≤ R / 2 := hη.2.trans hwindow.2.2.le
  have hu : R - η ∈ Ioc (0 : ℝ) (R - K) :=
    ⟨by linarith only [hwindow.1, hηR], by linarith only [hη.1]⟩
  have hlo := EmptyCore.potential_quadratic_lower n β.property.2.le hm
    hdata.2.1 hdata.2.2.1 hdata.2.2.2 hu
  simp only [sub_sub_cancel] at hlo
  exact ⟨hlo,
    EmptyCore.half_window_potential_upper (Nat.cast_nonneg n) hwindow.1.le β.property.1.le hη0 hηR hq,
    EmptyCore.half_window_potential_deriv_upper (Nat.cast_nonneg n) hwindow.1.le hη0 hηR hq,
    EmptyCore.half_window_potential_second_deriv_upper hn1 hwindow.1.le hηR hq⟩

end GiantVortex.Internal
end
