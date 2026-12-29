module

public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GiantVortex.Frozen.BoundedInterfaceKernelV1
import GiantVortex.PrivateGaussianMomentsBounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

namespace GiantVortex.InterfaceJacobiEndpointZero

private theorem physical_weight_tendsto_atBot
    (a : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun y : ℝ => Real.rpow |y| a * Real.exp (-k * y ^ 2 / 2))
      atBot (𝓝 (0 : ℝ)) := by
  have ht := (PrivateGaussianMoments.density_tendsto_zero a
    (show 0 < k / 2 from half_pos hk)).comp tendsto_neg_atBot_atTop
  apply ht.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
  dsimp only [Function.comp_def, PrivateGaussianMoments.density]
  rw [abs_of_neg hy, neg_sq]
  congr 1
  congr 1
  ring

/-- Every actual global raw field with the source's finite physical scalar
trace, BOTH magnetic left traces, and right POSITION decay is zero. Scalar
amplitude zero is allowed; no weighted membership or global bound is input. -/
theorem eq_zero_of_finite_scalar_trace_and_endpoint_limits
    (β : Set.Ioo (0 : ℝ) 4)
    (V : (ℝ → ℝ) × (ℝ → ℝ))
    (hV : InterfaceJacobiSolution β V)
    (hleft : ∃ A : ℝ,
      Tendsto (fun y : ℝ => V.1 y /
        (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)))
        atBot (𝓝 A))
    (hnormalized : Tendsto V.2 atBot (𝓝 0) ∧
      Tendsto (deriv V.2) atBot (𝓝 0))
    (hright : Tendsto V.1 atTop (𝓝 0) ∧
      Tendsto V.2 atTop (𝓝 0)) :
    V = (0, 0) := by
  obtain ⟨A, hA⟩ := hleft
  have hk : 0 < Real.sqrt (β : ℝ) := Real.sqrt_pos.2 β.property.1
  let M : ℝ → ℝ := fun y =>
    Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
      Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2)
  have hMzero : Tendsto M atBot (𝓝 (0 : ℝ)) :=
    physical_weight_tendsto_atBot ((Real.sqrt (β : ℝ) - 1) / 2) hk
  have hAratio : Tendsto (fun y : ℝ => V.1 y / M y) atBot (𝓝 A) := hA
  have hξleft : Tendsto V.1 atBot (𝓝 0) := by
    have hproduct : Tendsto (fun y : ℝ => (V.1 y / M y) * M y)
        atBot (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hAratio.mul hMzero
    apply hproduct.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    have hm : M y ≠ 0 := (mul_pos
      (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne) _) (Real.exp_pos _)).ne'
    exact div_mul_cancel₀ _ hm
  let f : ℝ → ℝ := fun y => |V.1 y| + |V.2 y|
  have hf : Continuous f :=
    hV.1.continuous.abs.add hV.2.1.continuous.abs
  have hfleft : Tendsto f atBot (𝓝 0) := by
    simpa only [f, abs_zero, zero_add] using hξleft.abs.add hnormalized.1.abs
  have hfright : Tendsto f atTop (𝓝 0) := by
    simpa only [f, abs_zero, zero_add] using hright.1.abs.add hright.2.abs
  have hboundedRange : Bornology.IsBounded (Set.range f) :=
    hf.isBounded_range_iff_isBigO_atTop_atBot.mpr
      ⟨hfright.isBigO_one ℝ, hfleft.isBigO_one ℝ⟩
  have hbounded : ∃ B : ℝ, ∀ y : ℝ, |V.1 y| + |V.2 y| ≤ B := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hboundedRange
    refine ⟨B, fun y => ?_⟩
    simpa only [f, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg (V.1 y)) (abs_nonneg (V.2 y)))]
      using hB (f y) ⟨y, rfl⟩
  exact (GiantVortex.bounded_interface_kernel β V hV.1 hV.2.1
    hV.2.2.1 hV.2.2.2 hbounded).2 hnormalized

end GiantVortex.InterfaceJacobiEndpointZero

end
