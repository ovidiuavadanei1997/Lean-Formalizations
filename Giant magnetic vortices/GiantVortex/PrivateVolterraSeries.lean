module

public import GiantVortex.PrivateVolterraOperator
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Banach-space Neumann summation under factorial iterate bounds.
These algebraic lemmas are applied to the literal operator after its analytic
iterate estimate is produced. The signed iterates are only dominated by the
positive exponential series; no equality of the two series is asserted. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateVolterraSeries

variable {c : ℝ}
local notation "E" => (Iic c →ᵇ ℝ)

@[expose] noncomputable def neumannSum (L : E →L[ℝ] E) (f : E) : E :=
  ∑' n : ℕ, (L : E → E)^[n] f

theorem summable_iterates (L : E →L[ℝ] E) (M : ℝ)
    (hb : ∀ (f : E) (n : ℕ), ‖(L : E → E)^[n] f‖ ≤ ‖f‖ * (M ^ n / n.factorial))
    (f : E) : Summable (fun n : ℕ => (L : E → E)^[n] f) := by
  exact ((Real.summable_pow_div_factorial M).mul_left ‖f‖).of_norm_bounded (hb f)

theorem neumannSum_eq_add (L : E →L[ℝ] E) (M : ℝ)
    (hb : ∀ (f : E) (n : ℕ), ‖(L : E → E)^[n] f‖ ≤ ‖f‖ * (M ^ n / n.factorial))
    (f : E) : neumannSum L f = f + L (neumannSum L f) := by
  have hs := summable_iterates L M hb f
  change (∑' n : ℕ, (L : E → E)^[n] f) = f + L (∑' n : ℕ, (L : E → E)^[n] f)
  rw [L.map_tsum hs, hs.tsum_eq_zero_add]
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']

theorem eq_zero_of_homogeneous (L : E →L[ℝ] E) (M : ℝ)
    (hb : ∀ (f : E) (n : ℕ), ‖(L : E → E)^[n] f‖ ≤ ‖f‖ * (M ^ n / n.factorial))
    (f : E) (hf : L f = f) : f = 0 := by
  have hit (n : ℕ) : (L : E → E)^[n] f = f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hf]
  have hlim : Tendsto (fun n : ℕ => ‖f‖ * (M ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul
      (FloorSemiring.tendsto_pow_div_factorial_atTop M))
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg f)
  exact ge_of_tendsto' hlim (fun n => by simpa only [hit n] using hb f n)

theorem eq_neumannSum_of_eq_add (L : E →L[ℝ] E) (M : ℝ)
    (hb : ∀ (f : E) (n : ℕ), ‖(L : E → E)^[n] f‖ ≤ ‖f‖ * (M ^ n / n.factorial))
    (f g : E) (hg : g = f + L g) : g = neumannSum L f := by
  have hs := neumannSum_eq_add L M hb f
  apply sub_eq_zero.mp
  apply eq_zero_of_homogeneous L M hb
  rw [map_sub]
  calc
    L g - L (neumannSum L f) = (f + L g) - (f + L (neumannSum L f)) := by abel
    _ = g - neumannSum L f := by rw [← hg, ← hs]

theorem factorial_hasSum_exp (H : ℝ) :
    HasSum (fun n : ℕ => H ^ n / n.factorial) (Real.exp H) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp H

theorem norm_neumannSum_le_exp (L : E →L[ℝ] E) (M : ℝ)
    (hb : ∀ (f : E) (n : ℕ), ‖(L : E → E)^[n] f‖ ≤ ‖f‖ * (M ^ n / n.factorial))
    (f : E) : ‖neumannSum L f‖ ≤ ‖f‖ * Real.exp M :=
  tsum_of_norm_bounded ((factorial_hasSum_exp M).mul_left ‖f‖) (hb f)

theorem exp_sub_one_le_mul_exp (H : ℝ) : Real.exp H - 1 ≤ H * Real.exp H := by
  have he := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg H) (Real.exp_pos H).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  linarith only [he]

theorem norm_neumannSum_one_sub_le (L : E →L[ℝ] E) (M : ℝ)
    (hb : ∀ (f : E) (n : ℕ), ‖(L : E → E)^[n] f‖ ≤ ‖f‖ * (M ^ n / n.factorial))
    (H : Iic c → ℝ)
    (hp : ∀ (x : Iic c) (n : ℕ),
      ‖((L : E → E)^[n] (1 : E)) x‖ ≤ H x ^ n / n.factorial)
    (x : Iic c) : ‖neumannSum L (1 : E) x - 1‖ ≤ Real.exp (H x) - 1 := by
  have hs := summable_iterates L M hb (1 : E)
  have heval := (BoundedContinuousFunction.evalCLM ℝ x).map_tsum hs
  have hsx := (BoundedContinuousFunction.evalCLM ℝ x).summable hs
  have hsplit := hsx.tsum_eq_zero_add
  simp only [BoundedContinuousFunction.evalCLM_apply] at heval hsx hsplit
  have hid : neumannSum L (1 : E) x - 1 =
      ∑' n : ℕ, ((L : E → E)^[n + 1] (1 : E)) x := by
    change (∑' n : ℕ, (L : E → E)^[n] (1 : E)) x - 1 = _
    rw [heval, hsplit]
    simp only [Function.iterate_zero_apply]
    change 1 + (∑' b : ℕ, ((L : E → E)^[b + 1] (1 : E)) x) - 1 = _
    exact add_sub_cancel_left 1 _
  rw [hid]
  have hm : HasSum (fun n : ℕ => H x ^ (n + 1) / (n + 1).factorial)
      (Real.exp (H x) - 1) := by
    simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      using (hasSum_nat_add_iff' 1).2 (factorial_hasSum_exp (H x))
  exact tsum_of_norm_bounded hm (fun n => hp x (n + 1))

end GiantVortex.PrivateVolterraSeries

end
