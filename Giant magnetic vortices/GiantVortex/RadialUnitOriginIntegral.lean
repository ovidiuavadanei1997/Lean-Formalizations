module

public import GiantVortex.RadialMinimizerUniformOriginJets
public import GiantVortex.UnitOriginPowerIntegral
public import GiantVortex.OriginWeightedPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three squared origin integrals appearing in the manuscript's far-core estimate. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem unit_origin_integral_of_minimum {n : ℕ} {β R : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4)) :
    MemLp (deriv (deriv U.1)) 2 (volume.restrict (Ioc 0 1)) ∧
    MemLp (fun r => deriv U.1 r / r) 2 (volume.restrict (Ioc 0 1)) ∧
    MemLp (fun r => (n : ℝ) ^ 2 * U.2 r ^ 2 * (U.1 r / r ^ 2)) 2
      (volume.restrict (Ioc 0 1)) ∧
    (∫ r in Ioc (0 : ℝ) 1,
      deriv (deriv U.1) r ^ 2 + (deriv U.1 r / r) ^ 2 +
        ((n : ℝ) ^ 2 * U.2 r ^ 2 * (U.1 r / r ^ 2)) ^ 2) ≤
      161 * (n : ℝ) ^ 4 * U.1 1 ^ 2 := by
  have hj := unit_origin_uniform_jets_of_minimum hn hβ hβ4 hU hmin hR hE
  have hφ := (RadialVariation.scalar_regularity_of_minimum hU hmin).1
  have hφD := hφ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hA : 0 ≤ U.1 1 := (hU.2.2.2.1 1 zero_lt_one).1
  have hσ : (0 : ℝ) ≤ (n / 3 : ℕ) - 2 := sub_nonneg.mpr (degree_origin_exponent_bounds hn).1
  have hI₂ := unit_power_memLp_and_integral_sq_le
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (n : ℝ))) hA)
    hσ (hφD.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))
    (fun r hr => (hj r hr).2.2)
  have hI₁ := unit_power_memLp_and_integral_sq_le (f := fun r => deriv U.1 r / r)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (Nat.cast_nonneg n)) hA)
    hσ (by simpa only [Pi.div_def, id_eq] using
      hφD.continuousOn.div continuousOn_id (fun r hr => ne_of_gt hr))
    (fun r hr => by simpa only [sub_sub, one_add_one_eq_two] using
      div_radius_power_bound hr.1 (hj r hr).2.1)
  have hI₀ := unit_power_memLp_and_integral_sq_le
    (f := fun r => (n : ℝ) ^ 2 * U.2 r ^ 2 * (U.1 r / r ^ 2))
    (mul_nonneg (sq_nonneg (n : ℝ)) hA) hσ
    (by simpa only [Pi.mul_def, Pi.pow_def, Pi.div_def, id_eq] using
      (((continuousOn_const : ContinuousOn (fun _ : ℝ => (n : ℝ) ^ 2) (Ioi 0)).mul
        (hU.2.1.pow 2)).mul
        (hφ.continuousOn.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (ne_of_gt hr)))))
    (fun r hr => by simpa only [mul_assoc] using
      (magnetic_radius_power_bound (N := (n : ℝ)) hr.1 (hU.2.2.2.1 r hr.1).2
        ((RadialMagnetic.magnetic_monotonicity_of_minimum (by omega) hU hmin).2.2.2 r hr.1)
        (hj r hr).1))
  refine ⟨hI₂.1, hI₁.1, hI₀.1, ?_⟩
  rw [integral_add (f := fun r => deriv (deriv U.1) r ^ 2 + (deriv U.1 r / r) ^ 2)
      (by simpa only [Pi.add_def] using hI₂.1.integrable_sq.add hI₁.1.integrable_sq) hI₀.1.integrable_sq,
    integral_add hI₂.1.integrable_sq hI₁.1.integrable_sq]
  have hnpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by decide : 2 ≤ 4)
  nlinarith only [hI₂.2, hI₁.2, hI₀.2, mul_le_mul_of_nonneg_right hnpow (sq_nonneg (U.1 1))]

end GiantVortex.RadialOrigin
end
