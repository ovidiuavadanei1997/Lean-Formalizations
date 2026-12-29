module

public import GiantVortex.ModifiedBesselWronskianConstancy
public import GiantVortex.ModifiedBesselIBounds
public import GiantVortex.HyperbolicLaplaceSmallArgument
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact normalization of the literal modified Bessel Wronskian.
The K derivatives use local real integral representatives at positive points. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

theorem I_zero_zero : I 0 0 = 1 := by
  simp [I, Real.pi_ne_zero]

theorem I_one_zero : I 1 0 = 0 := by
  rw [I_one_eq_mul_integral_sin_sq, zero_mul]

theorem K_zero_le_K_one (x : Ioi (0 : ℝ)) : K 0 x ≤ K 1 x := by
  rw [K_zero_eq_integral, K_one_eq_integral]
  apply integral_mono
  · simpa only [IntegrableOn, pow_zero, one_mul] using
      HyperbolicLaplace.integrable_cosh_pow_exp x.property 0
  · simpa only [IntegrableOn, pow_one] using
      HyperbolicLaplace.integrable_cosh_pow_exp x.property 1
  · intro t
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_cosh t)

private theorem tendsto_mul_zeroth_moment_I_one_zero :
    Tendsto (fun x : ℝ =>
      (x * ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t)) * I 1 x)
      (𝓝[>] 0) (𝓝 0) := by
  have hI : Tendsto (I 1) (𝓝[>] 0) (𝓝 0) := by
    simpa only [I_one_zero] using
      (hasDerivAt_I_one 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu := HyperbolicLaplace.tendsto_mul_first_moment_zero.mul hI
  simp only [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hK : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) := by
      simpa only [K_zero_eq_integral] using (K_pos 0 ⟨x, hx⟩).le
    exact mul_nonneg (mul_nonneg (show 0 ≤ x from hx.le) hK) (I_one_pos hx).le
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hK : (∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t)) ≤
        ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t) := by
      simpa only [K_zero_eq_integral, K_one_eq_integral] using K_zero_le_K_one ⟨x, hx⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (show 0 ≤ x from hx.le)) (I_one_pos hx).le

private theorem tendsto_integral_wronskian_zero :
    Tendsto (fun x : ℝ => x *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t)) * I 1 x +
       (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t)) * I 0 x))
      (𝓝[>] 0) (𝓝 1) := by
  have hI : Tendsto (I 0) (𝓝[>] 0) (𝓝 1) := by
    simpa only [I_zero_zero] using
      (hasDerivAt_I_zero 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [zero_add, one_mul, mul_add, mul_assoc] using
    tendsto_mul_zeroth_moment_I_one_zero.add
      (HyperbolicLaplace.tendsto_mul_first_moment_zero.mul hI)

theorem mul_K_I_wronskian_eq_one (x : Ioi (0 : ℝ)) :
    (x : ℝ) * (K 0 x * I 1 x + K 1 x * I 0 x) = 1 := by
  have hc : Tendsto (fun y : ℝ => y *
      ((∫ t in Ioi (0 : ℝ), Real.exp (-y * Real.cosh t)) * I 1 y +
       (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-y * Real.cosh t)) * I 0 y))
      (𝓝[>] 0) (𝓝 ((x : ℝ) * (K 0 x * I 1 x + K 1 x * I 0 x))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    simpa only [K_zero_eq_integral, K_one_eq_integral] using
      K_I_wronskian_eq x ⟨y, hy⟩
  exact tendsto_nhds_unique hc tendsto_integral_wronskian_zero

theorem wronskian_K_zero_I_zero (x : Ioi (0 : ℝ)) :
    K 0 x * deriv (I 0) (x : ℝ) -
      deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t))
        (x : ℝ) * I 0 x = 1 / (x : ℝ) := by
  rw [(hasDerivAt_I_zero (x : ℝ)).deriv, (hasDerivAt_integral_K_zero x).deriv]
  apply (eq_div_iff x.property.ne').mpr
  calc
    (K 0 x * I 1 x - -K 1 x * I 0 x) * (x : ℝ) =
        (x : ℝ) * (K 0 x * I 1 x + K 1 x * I 0 x) := by ring
    _ = 1 := mul_K_I_wronskian_eq_one x

theorem wronskian_K_one_I_one (x : Ioi (0 : ℝ)) :
    K 1 x * deriv (I 1) (x : ℝ) -
      deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ),
        Real.cosh t * Real.exp (-z * Real.cosh t))
        (x : ℝ) * I 1 x = 1 / (x : ℝ) := by
  rw [(hasDerivAt_integral_K_one x).deriv]
  apply (eq_div_iff x.property.ne').mpr
  calc
    (K 1 x * deriv (I 1) (x : ℝ) - -(K 0 x + K 1 x / (x : ℝ)) * I 1 x) *
        (x : ℝ) =
      (x : ℝ) * (K 0 x * I 1 x) + K 1 x * (I 1 x + (x : ℝ) * deriv (I 1) x) := by
        field_simp [x.property.ne']
        ring
    _ = (x : ℝ) * (K 0 x * I 1 x + K 1 x * I 0 x) := by
      rw [I_one_add_mul_deriv_I_one]
      ring
    _ = 1 := mul_K_I_wronskian_eq_one x

end GiantVortex.ModifiedBessel
end
