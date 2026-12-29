module

public import GiantVortex.PhysicalFullScalarTail
public import GiantVortex.PhysicalEndpointUniformBounds
public import GiantVortex.PhysicalEndpointWindowGeometry
public import GiantVortex.RadialUniformRadiusEventually
public import GiantVortex.PolynomialGaussianLogAbsorption
import Mathlib.Tactic.Linarith

/-! Actual full minimizers have uniformly small logarithmic endpoint data.
The physical scalar tail is proved before the arbitrary-tail endpoint estimate
is applied. The comparison frame retains its full raw characterization. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_actual_physical_endpoint_gaussian
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∃ Clog₀ : ℝ, 0 < Clog₀ ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ K : ℝ, K₀ ≤ K → ∀ Clog : ℝ, Clog₀ ≤ Clog →
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
              ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let T := Clog * Real.sqrt (Real.log R)
                let Φ : ℝ → ℝ := fun η => U.1 (R - η)
                let Γ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
                let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
                let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
                let H : ℝ → ℝ := fun η => Γ η - Γ₀ η
                ∃ hKT : K < T, ∃ hTR : T < R,
                  T ≤ R / 4 ∧ 2 * T < R - 1 ∧
                  ∀ D E : C(Ico K R, ℝ),
                    D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 →
                    (∃ F G : ℝ → ℝ,
                      (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
                      (∀ x : Ico K R,
                        HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                        HasDerivWithinAt G
                          (((Γ₀ x) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                          (Ico K R) (x : ℝ))) →
                    (∃ a : ℝ, 0 < a ∧ Tendsto
                      (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
                      (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) →
                    |H T| + (1 + T)⁻¹ * |deriv H T| ≤ C * Real.exp (-c * T ^ 2) ∧
                    |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
                      (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤
                        C * Real.exp (-c * T ^ 2) := by
  obtain ⟨L, hL, a, ha, S, hS, Ns, hNs, htail⟩ :=
    exists_uniform_physical_full_scalar_tail J hJ
  obtain ⟨B, hB, Kb, hKb, hbounds⟩ := exists_uniform_physical_endpoint_bounds J hJ
  have hgap : 0 < (2 * a - a / 2) / ((9 : ℝ) + 1) := by linarith only [ha]
  refine ⟨max Kb L, hKb.trans (le_max_left _ _),
    1 + 1 / ((2 * a - a / 2) / ((9 : ℝ) + 1)),
    add_pos zero_lt_one (one_div_pos.mpr hgap), a / 2, max B S,
    half_pos ha, hB.trans_le (le_max_left _ _), fun K hK Clog hClog => ?_⟩
  obtain ⟨Nb, hNb, hb⟩ := hbounds K ((le_max_left _ _).trans hK)
  have hClogpos : 0 < Clog :=
    (add_pos zero_lt_one (one_div_pos.mpr hgap)).trans_le hClog
  obtain ⟨Nr, hNr, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    ((physical_endpoint_window_eventually (max B S) a K Clog ha hClogpos).and
      (logarithmic_window_eventually Clog K hClogpos))
  refine ⟨max Nb (max Ns Nr), hNb.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R T Φ Γ Γ₀ Ψ H
  have hw := hr β hβ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) U hU hmin
  have hTR : T < R := by linarith only [hw.1.1, hw.2.2.2]
  have hquarter : T ≤ R / 4 := by linarith only [hw.2.2.2]
  refine ⟨hw.1.2.1, hTR, hquarter, hw.1.2.2.1, ?_⟩
  intro D E hDK hODE hlim
  have ht := htail β hβ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    U hU hmin T ⟨((le_max_right Kb L).trans hK).trans hw.1.2.1.le, hquarter⟩
  have htC : ∀ η ∈ Ico T R, |Φ η| + (1 + η)⁻¹ * |deriv Φ η| ≤
      max B S * Real.exp (-a * T ^ 2) :=
    fun η hη => (ht η hη).trans
      (mul_le_mul_of_nonneg_right (le_max_right B S) (Real.exp_pos _).le)
  have hend := hb β hβ n ((le_max_left _ _).trans hn) U hU hmin T
    (max B S * Real.exp (-a * T ^ 2)) hw.1.2.1 hTR hw.1.2.2.1
    (mul_nonneg (hB.trans_le (le_max_left _ _)).le (Real.exp_pos _).le)
    hw.1.2.2.2.1 D E hDK hODE hlim htC
  have habsorb : max B S * R ^ (9 : ℕ) * (max B S * Real.exp (-a * T ^ 2)) ^ 2 ≤
      max B S * Real.exp (-(a / 2) * T ^ 2) := by
    simpa only [Real.rpow_ofNat] using logarithmic_polynomial_gaussian_absorption
      (by linarith only [hw.1.1] : 1 ≤ R) (by norm_num : (0 : ℝ) ≤ 9)
      ha (half_lt_self ha) (hB.le.trans (le_max_left _ _)) hw.1.2.2.2.2 hClog
  have hcoeff : B * R ^ (9 : ℕ) * (max B S * Real.exp (-a * T ^ 2)) ^ 2 ≤
      max B S * R ^ (9 : ℕ) * (max B S * Real.exp (-a * T ^ 2)) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left B S)
        (pow_nonneg (by linarith only [hw.1.1]) 9)) (sq_nonneg _)
  exact ⟨hend.1.trans (hcoeff.trans habsorb), hend.2.trans (hcoeff.trans habsorb)⟩

end GiantVortex.RadialCore
end
