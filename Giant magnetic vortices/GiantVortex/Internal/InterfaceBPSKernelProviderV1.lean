module

public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.SpecialFunctions.Exp
import GiantVortex.Frozen.BoundedInterfaceKernelV1
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.NormNum

/-!
# Triviality in the normalized BPS endpoint class

The finite Gaussian ratio supplies the missing left positional limit.
Continuity and both positional endpoint limits produce the global value
bound required by the proved bounded-kernel theorem.
-/

public section

open Filter
open scoped Topology

namespace GiantVortex.Internal

private theorem bps_gaussian_tendsto_atBot :
    Tendsto (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Function.comp_def, neg_sq] using
      hp.comp tendsto_neg_atBot_atTop
  have hnegative : Tendsto (fun y : ℝ => -(y ^ 2)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp hsq
  exact Real.tendsto_exp_atBot.comp
    (hnegative.atBot_div_const (by norm_num : (0 : ℝ) < 2))

/-- Exact normalized endpoint-kernel implementation below its public anchor. -/
theorem interface_bps_kernel_v1
    (β : Set.Ioo (0 : ℝ) 4) (_hβ : (β : ℝ) = 1)
    (V : (ℝ → ℝ) × (ℝ → ℝ))
    (hV : InterfaceJacobiSolution β V)
    (hleft : ∃ A : ℝ,
      Tendsto (fun y : ℝ => V.1 y / Real.exp (-(y ^ 2) / 2))
        atBot (𝓝 A))
    (hnormalized :
      Tendsto V.2 atBot (𝓝 0) ∧
      Tendsto (deriv V.2) atBot (𝓝 0))
    (hright :
      Tendsto V.1 atTop (𝓝 0) ∧
      Tendsto V.2 atTop (𝓝 0)) :
    V = (0, 0) := by
  obtain ⟨A, hA⟩ := hleft
  have hξleft : Tendsto V.1 atBot (𝓝 0) := by
    have hproduct := hA.mul bps_gaussian_tendsto_atBot
    have hcancel :
        (fun y : ℝ => V.1 y / Real.exp (-(y ^ 2) / 2) *
          Real.exp (-(y ^ 2) / 2)) = V.1 := by
      funext y
      exact div_mul_cancel₀ _ (Real.exp_ne_zero _)
    simpa only [hcancel, mul_zero] using hproduct
  let f : ℝ → ℝ := fun y => |V.1 y| + |V.2 y|
  have hf : Continuous f :=
    hV.1.continuous.abs.add hV.2.1.continuous.abs
  have hfleft : Tendsto f atBot (𝓝 0) := by
    simpa only [f, abs_zero, zero_add] using
      hξleft.abs.add hnormalized.1.abs
  have hfright : Tendsto f atTop (𝓝 0) := by
    simpa only [f, abs_zero, zero_add] using
      hright.1.abs.add hright.2.abs
  have hboundedRange : Bornology.IsBounded (Set.range f) :=
    hf.isBounded_range_iff_isBigO_atTop_atBot.mpr
      ⟨hfright.isBigO_one ℝ, hfleft.isBigO_one ℝ⟩
  have hbounded : ∃ M : ℝ, ∀ y : ℝ, |V.1 y| + |V.2 y| ≤ M := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hboundedRange
    refine ⟨M, fun y => ?_⟩
    simpa only [f, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg (V.1 y)) (abs_nonneg (V.2 y)))]
      using hM (f y) ⟨y, rfl⟩
  exact (GiantVortex.bounded_interface_kernel β V hV.1 hV.2.1
    hV.2.2.1 hV.2.2.2 hbounded).2 hnormalized

end GiantVortex.Internal

end
