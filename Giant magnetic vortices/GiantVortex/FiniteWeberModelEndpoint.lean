module

public import GiantVortex.FiniteWeberModels
public import GiantVortex.FiniteWeberModelKernelNormalization
public import Mathlib.Topology.Algebra.Order.Field

/-! At the action base the WKB model is exactly the inverse square-root
amplitude. Convergence of d/D there therefore gives the actual value limit. -/

public section
open Filter Set
open scoped Topology
namespace GiantVortex.FiniteWeber

theorem model_at_base (p : ℝ → ℝ) (L : ℝ) :
    model p L (-1) 1 L = (Real.sqrt (p L))⁻¹ := by
  simp only [model, action, intervalIntegral.integral_same, mul_zero, Real.exp_zero,
    one_mul, mul_one]

theorem value_tendsto_of_factor {ι : Type*} {l : Filter ι} {p : ι → ℝ → ℝ}
    {q : ℝ → ℝ} {d : ι → ℝ → ℝ} {u : ℝ → ℝ} {L : ℝ}
    (hp : Tendsto (fun i => p i L) l (𝓝 (q L))) (hq : 0 < q L)
    (hf : Tendsto (fun i => d i L / model (p i) L (-1) 1 L) l
      (𝓝 (u L / model q L (-1) 1 L))) :
    Tendsto (fun i => d i L) l (𝓝 (u L)) := by
  have hD : Tendsto (fun i => model (p i) L (-1) 1 L) l (𝓝 (model q L (-1) 1 L)) := by
    simp only [model_at_base]
    exact (Real.continuous_sqrt.tendsto (q L) |>.comp hp).inv₀ (Real.sqrt_pos.mpr hq).ne'
  have hD0 : model q L (-1) 1 L ≠ 0 :=
    (FiniteWeberModelKernel.model_pos zero_lt_one hq).ne'
  have ht := hf.mul hD
  rw [div_mul_cancel₀ _ hD0] at ht
  apply ht.congr'
  filter_upwards [hp.eventually (lt_mem_nhds hq)] with i hi
  exact div_mul_cancel₀ _ (FiniteWeberModelKernel.model_pos zero_lt_one hi).ne'

end GiantVortex.FiniteWeber
end
