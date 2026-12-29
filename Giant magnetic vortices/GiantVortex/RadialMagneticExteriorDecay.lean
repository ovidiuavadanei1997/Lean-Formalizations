module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
public import GiantVortex.ScalarExponentialBarrier
import GiantVortex.RadialScalarMonotonicityOfMinimum
import GiantVortex.RadialTranslatedEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Magnetic exterior decay after an actual scalar entry value. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

theorem magnetic_exponential_bound_of_entry {n : ℕ} {β ρ : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hρ : 0 < ρ) (hentry : 1 / 2 ≤ U.1 ρ) :
    ∀ u ∈ Ici ρ,
      0 ≤ (n : ℝ) / u * U.2 u ∧
        (n : ℝ) / u * U.2 u ≤ ((n : ℝ) / ρ * U.2 ρ) * Real.exp (-(1 / 2 : ℝ) * (u - ρ)) := by
  obtain ⟨_hφ, ha, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  let Γ : ℝ → ℝ := fun u => (n : ℝ) / u * U.2 u
  have hΓ : ContDiffOn ℝ 2 Γ (Ioi 0) := by
    intro u hu
    have hh := (RadialTranslationCalculus.contDiffAt_weighted_translate
      (n := (n : ℝ)) (R := 0) (y := u) ha (by simpa only [zero_add, mem_Ioi] using hu)).contDiffWithinAt
        (s := Ioi (0 : ℝ))
    simpa only [zero_add] using hh
  have hlim : Tendsto Γ atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.const_mul (n : ℝ)).mul hU.2.2.2.2.2.2.2.1
    simpa only [Γ, div_eq_mul_inv, mul_zero, zero_mul] using hh
  have hφlower : ∀ u ∈ Ici ρ, 1 / 2 ≤ U.1 u := fun u hu =>
    hentry.trans ((RadialScalarTurn.scalar_monotone_of_minimum hn hβ hU hmin)
      hρ (hρ.trans_le hu) hu)
  have hA : 0 ≤ Γ ρ := mul_nonneg (div_nonneg (Nat.cast_nonneg n) hρ.le)
    (hU.2.2.2.1 ρ hρ).2
  have hbound := scalar_exponential_supersolution (f := Γ) (p := fun u => u⁻¹)
    (V := fun u => u⁻¹ ^ 2 + 2 * U.1 u ^ 2) (g := fun _ => 0)
    (A := Γ ρ) (rate := 1 / 2) hρ (by norm_num) hΓ hlim le_rfl
    (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
  · exact fun u hu => ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg n) (hρ.trans_le hu).le)
      (hU.2.2.2.1 u (hρ.trans_le hu)).2, hbound u hu⟩
  · have hh := hφlower u hu.le
    nlinarith only [hh, sq_nonneg (U.1 u - 1 / 2), sq_nonneg u⁻¹]
  · have hh := RadialTranslationCalculus.translated_gauge_equation
      (n := (n : ℝ)) (R := 0) (y := u) ha
      (by simpa only [zero_add] using hρ.trans hu)
      (by simpa only [zero_add] using (heq u (hρ.trans hu)).2)
    simp only [zero_add] at hh
    change deriv (deriv Γ) u + u⁻¹ * deriv Γ u -
      (u⁻¹ ^ 2 + 2 * U.1 u ^ 2) * Γ u = -(0 : ℝ)
    change deriv (deriv Γ) u + u⁻¹ * deriv Γ u - u⁻¹ ^ 2 * Γ u = 2 * Γ u * U.1 u ^ 2 at hh
    nlinarith only [hh]
  · have hh := hφlower u hu.le
    have huinv : 0 ≤ u⁻¹ := inv_nonneg.mpr (hρ.trans hu).le
    have hmargin : 0 ≤ u⁻¹ ^ 2 + 2 * U.1 u ^ 2 + u⁻¹ * (1 / 2) - (1 / 2 : ℝ) ^ 2 := by
      nlinarith only [hh, sq_nonneg (U.1 u - 1 / 2), sq_nonneg u⁻¹, huinv]
    exact mul_nonneg hmargin (mul_nonneg hA (Real.exp_pos _).le)

end GiantVortex.RadialExterior
end
