module

public import GiantVortex.InterfaceFirstOrderLeft
public import GiantVortex.InterfaceFirstOrderRight
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open Set Filter
open scoped Topology

namespace GiantVortex.InterfaceTailLimit

private theorem gaussian_zero {c : ℝ} (hc : 0 < c) (D : ℝ) :
    Tendsto (fun y : ℝ => D * Real.exp (-c * y ^ 2)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
    have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Function.comp_def, neg_sq] using hp.comp tendsto_neg_atBot_atTop
  have he := Real.tendsto_exp_atBot.comp
    (hsq.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  simpa only [mul_zero, Function.comp_def] using he.const_mul D

private theorem exponential_zero {c : ℝ} (hc : 0 < c) (D : ℝ) :
    Tendsto (fun y : ℝ => D * Real.exp (-c * y)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  simpa only [mul_zero, Function.comp_def, id_eq] using he.const_mul D

/-- Actual pointwise limits preserve all four normalized interface endpoints;
no limit-profile regularity, ODE, derivative limit, classification or tail
estimate is an input. Both coefficients and background profiles may vary. -/
theorem endpoints_of_pointwise_limit
    {b a : ℝ} (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) (β : Ioo (0 : ℝ) 4)
    (Us : ℕ → (ℝ → ℝ) × (ℝ → ℝ)) (Φ Γ : ℝ → ℝ)
    (hbβ : ∀ n, b ≤ (βs n : ℝ))
    (hU : ∀ n, InterfaceSolution (βs n) (Us n))
    (hβ : Tendsto (fun n => (βs n : ℝ)) atTop (𝓝 (β : ℝ)))
    (hΦ : ∀ y, Tendsto (fun n => (Us n).1 y) atTop (𝓝 (Φ y)))
    (hΓ : ∀ y, Tendsto (fun n => (Us n).2 y) atTop (𝓝 (Γ y))) :
    Tendsto Φ atBot (𝓝 0) ∧
      Tendsto (fun y => Γ y + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) ∧
      Tendsto Φ atTop (𝓝 1) ∧ Tendsto Γ atTop (𝓝 0) := by
  obtain ⟨CL, _hCL, hL⟩ :=
    InterfaceFirstOrderLeft.exists_uniform_first_order_left_bound hb ha hba
  obtain ⟨CR, _hCR, hR⟩ :=
    InterfaceFirstOrderRight.exists_uniform_first_order_right_bound hb ha hba
  have hsqrt : Tendsto (fun n => Real.sqrt (βs n : ℝ)) atTop
      (𝓝 (Real.sqrt (β : ℝ))) :=
    (Real.continuous_sqrt.tendsto (β : ℝ)).comp hβ
  have hleft (y : ℝ) (hy : y ≤ -1) :
      |Φ y| + |Γ y + Real.sqrt (β : ℝ) * y| ≤
        CL * Real.exp (-(Real.sqrt (b / 2) / 4) * y ^ 2) := by
    have hp := (hΦ y).abs.add ((hΓ y).add (hsqrt.mul_const y)).abs
    apply le_of_tendsto hp
    apply Eventually.of_forall
    intro n
    have h := hL (βs n) (hbβ n) (Us n) (hU n) y hy
    linarith only [h, abs_nonneg (deriv (Us n).1 y),
      abs_nonneg (deriv (Us n).2 y + Real.sqrt (βs n : ℝ))]
  have hright (y : ℝ) (hy : 1 ≤ y) :
      |1 - Φ y| + |Γ y| ≤ CR * Real.exp (-Real.sqrt (b / 8) * y) := by
    have hp : Tendsto (fun n => |1 - (Us n).1 y| + |(Us n).2 y|) atTop
        (𝓝 (|1 - Φ y| + |Γ y|)) :=
      (tendsto_const_nhds.sub (hΦ y)).abs.add (hΓ y).abs
    apply le_of_tendsto hp
    apply Eventually.of_forall
    intro n
    have h := hR (βs n) (hbβ n) (Us n) (hU n) y hy
    linarith only [h, abs_nonneg (deriv (Us n).1 y), abs_nonneg (deriv (Us n).2 y)]
  have hqL : 0 < Real.sqrt (b / 2) / 4 :=
    div_pos (Real.sqrt_pos.mpr (by linarith only [hb])) (by norm_num)
  have hqR : 0 < Real.sqrt (b / 8) :=
    Real.sqrt_pos.mpr (by linarith only [hb])
  have hLzero := gaussian_zero hqL CL
  have hRzero := exponential_zero hqR CR
  have hΦleft : Tendsto Φ atBot (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y => CL * Real.exp (-(Real.sqrt (b / 2) / 4) * y ^ 2))
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
      rw [Real.norm_eq_abs]
      linarith only [hleft y hy, abs_nonneg (Γ y + Real.sqrt (β : ℝ) * y)]
    · exact hLzero
  have hΓleft : Tendsto (fun y => Γ y + Real.sqrt (β : ℝ) * y) atBot (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y => CL * Real.exp (-(Real.sqrt (b / 2) / 4) * y ^ 2))
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
      rw [Real.norm_eq_abs]
      linarith only [hleft y hy, abs_nonneg (Φ y)]
    · exact hLzero
  have hu : Tendsto (fun y => 1 - Φ y) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y => CR * Real.exp (-Real.sqrt (b / 8) * y))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      rw [Real.norm_eq_abs]
      linarith only [hright y hy, abs_nonneg (Γ y)]
    · exact hRzero
  have hΦright : Tendsto Φ atTop (𝓝 1) := by
    simpa only [sub_zero, sub_sub_cancel] using
      (tendsto_const_nhds.sub hu : Tendsto (fun y => 1 - (1 - Φ y)) atTop (𝓝 (1 - 0)))
  have hΓright : Tendsto Γ atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y => CR * Real.exp (-Real.sqrt (b / 8) * y))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      rw [Real.norm_eq_abs]
      linarith only [hright y hy, abs_nonneg (1 - Φ y)]
    · exact hRzero
  exact ⟨hΦleft, hΓleft, hΦright, hΓright⟩

end GiantVortex.InterfaceTailLimit

end
