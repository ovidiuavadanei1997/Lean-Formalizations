module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.InterfaceFirstOrderLeft
public import GiantVortex.PrivateGaussianMomentsBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual interface traces and explicit Gaussian reference moments. No
finite quotient of Phi by a model or a physical scalar mode is assumed. -/

public section

open Set Real Filter
open scoped Topology

namespace GiantVortex.LeftlineActualPhiAmplitudeV1

open PrivateGaussianMoments

private theorem physical_model_eq_density (k a : ℝ) {y : ℝ} (hy : y < 0) :
    density a (k / 2) (-y) = |y| ^ a * Real.exp (-k * y ^ 2 / 2) := by
  dsimp only [density]
  rw [abs_of_neg hy, neg_sq]
  congr 1
  congr 1
  ring

private theorem physical_model_moments_tendsto_zero (k a : ℝ) (hk : 0 < k) :
    let M := fun y : ℝ => |y| ^ a * Real.exp (-k * y ^ 2 / 2)
    Tendsto M atBot (𝓝 0) ∧
      Tendsto (fun y : ℝ => y * M y) atBot (𝓝 0) ∧
      Tendsto (fun y : ℝ => y ^ 2 * M y) atBot (𝓝 0) := by
  let M := fun y : ℝ => |y| ^ a * Real.exp (-k * y ^ 2 / 2)
  have hρ (r : ℝ) : Tendsto (fun y : ℝ => density r (k / 2) (-y)) atBot (𝓝 0) :=
    (density_tendsto_zero r (div_pos hk (by norm_num))).comp tendsto_neg_atBot_atTop
  refine ⟨?_, ?_, ?_⟩
  · apply (hρ a).congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    exact physical_model_eq_density k a hy
  · have hn : Tendsto (fun y : ℝ => -density (a + 1) (k / 2) (-y)) atBot (𝓝 0) := by
      simpa only [neg_zero] using (hρ (a + 1)).neg
    apply hn.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    rw [density_shift a (k / 2) (neg_pos.mpr hy), physical_model_eq_density k a hy]
    ring
  · apply (hρ (a + 2)).congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    rw [show a + 2 = (a + 1) + 1 by ring,
      density_shift (a + 1) (k / 2) (neg_pos.mpr hy),
      density_shift a (k / 2) (neg_pos.mpr hy), physical_model_eq_density k a hy]
    ring

/-- The actual canonical interface first derivative tends to zero at the
left end, from the canonical first-order Gaussian estimate. This is an
actual derivative trace, not differentiation of a value asymptotic. -/
theorem actual_scalar_velocity_tendsto_zero (β : Ioo (0 : ℝ) 4) :
    Tendsto (deriv (interfaceOrbit β).1) atBot (𝓝 0) := by
  have hCompact : IsCompact (closure ({β} : Set (Ioo (0 : ℝ) 4))) := by
    simpa only [closure_singleton] using (isCompact_singleton : IsCompact ({β} : Set (Ioo (0 : ℝ) 4)))
  obtain ⟨b, a, hb, ha, hba, hlower⟩ :=
    InterfaceParameterWindow.exists_common_bounds {β} hCompact
  obtain ⟨A, hA, hbound⟩ :=
    InterfaceFirstOrderLeft.exists_uniform_first_order_left_bound hb ha hba
  have hU : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  let c : ℝ := Real.sqrt (b / 2) / 4
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr (div_pos hb (by norm_num))) (by norm_num)
  have hgauss : Tendsto (fun y : ℝ => Real.exp (-c * y ^ 2)) atBot (𝓝 0) := by
    apply ((density_tendsto_zero 0 hc).comp tendsto_neg_atBot_atTop).congr
    intro y
    change density 0 c (-y) = Real.exp (-c * y ^ 2)
    simp only [density, Real.rpow_zero, one_mul, neg_sq]
  have hnorm : Tendsto (fun y : ℝ => ‖deriv (interfaceOrbit β).1 y‖) atBot (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun y => norm_nonneg _)) ?_
      (by simpa only [mul_zero] using hgauss.const_mul A)
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
    have ht := hbound β (hlower β (subset_closure (by simp))) (interfaceOrbit β) hU y hy
    rw [Real.norm_eq_abs]
    change |deriv (interfaceOrbit β).1 y| ≤ A * Real.exp (-c * y ^ 2)
    dsimp only [c]
    linarith only [ht, abs_nonneg ((interfaceOrbit β).1 y),
      abs_nonneg ((interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y),
      abs_nonneg (deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ))]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Actual affine normalization of Gamma and Phi's actual zero trace, with
true Gaussian moments, produce the scalar potential times model zero trace.
The power a is arbitrary; no quotient of Phi by M is an input. -/
theorem actual_scalar_potential_gaussian_traces (β : Ioo (0 : ℝ) 4) (a : ℝ) :
    let M := fun y : ℝ => |y| ^ a * Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)
    Tendsto M atBot (𝓝 0) ∧
      Tendsto (fun y : ℝ =>
        ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * ((interfaceOrbit β).1 y ^ 2 - 1)) * M y)
        atBot (𝓝 0) := by
  let k := Real.sqrt (β : ℝ)
  let M := fun y : ℝ => |y| ^ a * Real.exp (-k * y ^ 2 / 2)
  let g := fun y : ℝ => (interfaceOrbit β).2 y + k * y
  have hU : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hΦ : Tendsto (interfaceOrbit β).1 atBot (𝓝 0) := hU.2.2.2.2.1
  have hg : Tendsto g atBot (𝓝 0) := hU.2.2.2.2.2.1
  have hm := physical_model_moments_tendsto_zero k a (Real.sqrt_pos.mpr β.property.1)
  have hΓM : Tendsto (fun y : ℝ => (interfaceOrbit β).2 y ^ 2 * M y) atBot (𝓝 0) := by
    have ht := ((hm.2.2.const_mul (k ^ 2)).sub
      ((hg.mul hm.2.1).const_mul (2 * k))).add ((hg.pow 2).mul hm.1)
    have ht0 : Tendsto (fun y : ℝ =>
        k ^ 2 * (y ^ 2 * M y) - (2 * k) * (g y * (y * M y)) + g y ^ 2 * M y)
        atBot (𝓝 0) := by
      simpa only [mul_zero, zero_mul, sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] using ht
    apply ht0.congr
    intro y
    dsimp only [g]
    ring
  refine ⟨hm.1, ?_⟩
  have hrest := (((hΦ.pow 2).sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1))).mul hm.1).const_mul (β : ℝ)
  have ht : Tendsto (fun y : ℝ =>
      (interfaceOrbit β).2 y ^ 2 * M y +
        (β : ℝ) * (((interfaceOrbit β).1 y ^ 2 - 1) * M y)) atBot (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_sub, mul_zero, zero_add] using hΓM.add hrest
  apply ht.congr
  intro y
  ring

end GiantVortex.LeftlineActualPhiAmplitudeV1

end
