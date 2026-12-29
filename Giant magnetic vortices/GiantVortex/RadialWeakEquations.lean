module

public import GiantVortex.RadialFirstVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Weak scalar and magnetic equations produced from full radial minimality.
The magnetic equation requires nonzero winding, as in the manuscript. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

theorem scalar_weak_equation_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi 0) :
    (∫ r in Ioi (0 : ℝ), r * deriv U.1 r * deriv ψ r +
      ((n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r +
        β * r * U.1 r * (U.1 r ^ 2 - 1)) * ψ r) = 0 := by
  obtain ⟨a, b, ha, _, _, hab, hsupport⟩ := RadialH1Ordinary.positive_interval_containing_test hc hs
  have hv := first_variation_on_interval (χ := fun _ => 0) hU hmin ha hab
    hψ hc (hsupport.trans Ioo_subset_Icc_self) contDiff_const
    (by simp [HasCompactSupport]) (by simp)
  have he : 2 * (∫ r in Ioi (0 : ℝ), r * deriv U.1 r * deriv ψ r +
      ((n : ℝ) ^ 2 / r * U.2 r ^ 2 * U.1 r +
        β * r * U.1 r * (U.1 r ^ 2 - 1)) * ψ r) = 0 := by
    rw [← integral_const_mul]
    calc
      _ = _ := integral_congr_ae (Eventually.of_forall fun r => by
        simp only [deriv_const, mul_zero, zero_add]
        ring)
      _ = 0 := hv
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

theorem magnetic_weak_equation_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi 0) :
    (∫ r in Ioi (0 : ℝ), (deriv U.2 r / r) * deriv ψ r +
      (2 * U.2 r * U.1 r ^ 2 / r) * ψ r) = 0 := by
  obtain ⟨a, b, ha, _, _, hab, hsupport⟩ := RadialH1Ordinary.positive_interval_containing_test hc hs
  have hv := first_variation_on_interval (ψ := fun _ => 0) hU hmin ha hab
    contDiff_const (by simp [HasCompactSupport]) (by simp)
    hψ hc (hsupport.trans Ioo_subset_Icc_self)
  have he : (n : ℝ) ^ 2 * (∫ r in Ioi (0 : ℝ), (deriv U.2 r / r) * deriv ψ r +
      (2 * U.2 r * U.1 r ^ 2 / r) * ψ r) = 0 := by
    rw [← integral_const_mul]
    calc
      _ = _ := integral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : r ≠ 0 := ne_of_gt hr
        simp only [deriv_const, mul_zero, add_zero]
        field_simp)
      _ = 0 := hv
  exact (mul_eq_zero.mp he).resolve_left
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))

end GiantVortex.RadialVariation
end
