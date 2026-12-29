module

public import GiantVortex.RadialScalarSecondAwayOrigin
public import GiantVortex.RadialUnitOriginIntegral
public import GiantVortex.RadialMinimizerOriginL2
public import GiantVortex.PositiveRayContinuousLp
public import GiantVortex.FiniteIntervalSquareBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical far-core square integrals from the actual scalar envelope and origin estimates. -/

public section
open Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem core_scalar_integrals_of_minimum {n : ℕ} {β R T E : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R)
    (hchar : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0]
      (fun r : ℝ => r ^ 4))
    (hT : 1 ≤ T) (hTR : T ≤ R) (hE : 0 ≤ E)
    (hcore : ∀ r ∈ Ioc (0 : ℝ) T,
      U.1 r + |deriv U.1 r| / (1 + R - r) ≤ E) :
    MemLp (fun r => (1 + (R - r) ^ 2) * U.1 r) 2 (volume.restrict (Ioc 0 T)) ∧
    MemLp (deriv (deriv U.1)) 2 (volume.restrict (Ioc 0 T)) ∧
    (∫ r in Ioc (0 : ℝ) T,
      ((1 + (R - r) ^ 2) * U.1 r) ^ 2 + deriv (deriv U.1) r ^ 2) ≤
      (R * (1 + R ^ 2) ^ 2 + 161 * (n : ℝ) ^ 4 +
        R * ((n : ℝ) ^ 2 + R + 5) ^ 2) * E ^ 2 := by
  have hlocal := (scalar_origin_traces_and_memLp_of_minimum (by omega) hβ hU hmin).2.2
    T (zero_lt_one.trans_le hT)
  have hw : MemLp (fun r => (1 + (R - r) ^ 2) * U.1 r) 2
      (volume.restrict (Ioc 0 T)) :=
    (RadialVariation.continuous_mul_memLp_two_Icc (by fun_prop) hlocal.1).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have h₂ : MemLp (deriv (deriv U.1)) 2 (volume.restrict (Ioc 0 T)) :=
    hlocal.2.2.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hv : ∀ r ∈ Ioc (0 : ℝ) T, |U.1 r| ≤ E := fun r hr =>
    (abs_of_nonneg (hU.2.2.2.1 r hr.1).1).trans_le
      (core_value_and_first_bounds (hU.2.2.2.1 r hr.1).1 hE hr.1.le
        (hr.2.trans hTR) (hcore r hr)).1
  obtain ⟨hi₂, hi₁, hi₀, hI⟩ := unit_origin_integral_of_minimum hn hβ hβ4 hU hmin hR hchar
  have hsmall : (∫ r in Ioc (0 : ℝ) 1, deriv (deriv U.1) r ^ 2) ≤
      161 * (n : ℝ) ^ 4 * U.1 1 ^ 2 :=
    (setIntegral_mono_on (g := fun r => deriv (deriv U.1) r ^ 2 +
        (deriv U.1 r / r) ^ 2 + ((n : ℝ) ^ 2 * U.2 r ^ 2 * (U.1 r / r ^ 2)) ^ 2)
      hi₂.integrable_sq
      (by simpa only [IntegrableOn, Pi.add_def] using
        ((hi₂.integrable_sq.add hi₁.integrable_sq).add hi₀.integrable_sq)) measurableSet_Ioc
      (fun r _ => by
        nlinarith only [sq_nonneg (deriv U.1 r / r),
          sq_nonneg ((n : ℝ) ^ 2 * U.2 r ^ 2 * (U.1 r / r ^ 2))])).trans hI
  have h1sq : U.1 1 ^ 2 ≤ E ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (U.1 1)) hE).mpr (hv 1 ⟨zero_lt_one, hT⟩)
  have hsecond := IntervalCalculus.integral_sq_Ioc_le_of_split_bound hT hTR
    (mul_nonneg (show 0 ≤ (n : ℝ) ^ 2 + R + 5 by nlinarith only [hR, sq_nonneg (n : ℝ)]) hE)
    h₂.integrable_sq
    (hsmall.trans (mul_le_mul_of_nonneg_left h1sq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 161) (pow_nonneg (Nat.cast_nonneg n) 4))))
    (fun r hr => (scalar_away_origin_jets_of_core_envelope (by omega) hβ hβ4 hU hmin
      hr.1.le (hr.2.trans hTR) hE (hcore r ⟨zero_lt_one.trans hr.1, hr.2⟩)).2.2)
  have hweighted := IntervalCalculus.integral_sq_Ioc_le_of_bound
    (zero_le_one.trans hT) (mul_nonneg (add_nonneg zero_le_one (sq_nonneg R)) hE)
    (fun r (hr : r ∈ Ioc (0 : ℝ) T) =>
      core_weighted_value_bound hr.1.le (hr.2.trans hTR) (hv r hr))
  refine ⟨hw, h₂, ?_⟩
  rw [integral_add hw.integrable_sq h₂.integrable_sq]
  exact (add_le_add (hweighted.trans (mul_le_mul_of_nonneg_right
    (by simpa only [sub_zero] using hTR : T - 0 ≤ R) (sq_nonneg ((1 + R ^ 2) * E))))
    hsecond).trans_eq (by ring)

end GiantVortex.RadialOrigin
end
