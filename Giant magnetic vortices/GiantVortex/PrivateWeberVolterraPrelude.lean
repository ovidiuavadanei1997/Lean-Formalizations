module

public import GiantVortex.PrivateWeberModelKernel
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual reflected model kernel and literal Volterra values; no BCF output is selected. -/

public section

open Real Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberVolterra

@[expose] noncomputable def modelCoefficient (ν : ℝ) : ℝ :=
  ((ν - 1) / 2) * (((ν - 1) / 2) - 1)

@[expose] noncomputable def reflectedKernel (ν x s : ℝ) : ℝ :=
  PrivateWeberModelKernel.kernel ν (-x) (-s)

theorem reflectedKernel_zero_of_lt (ν : ℝ) {x s : ℝ} (hsx : s < x) :
    reflectedKernel ν x s = 0 := by
  simp only [reflectedKernel, PrivateWeberModelKernel.kernel,
    Icc_eq_empty_of_lt (neg_lt_neg hsx), setIntegral_empty, mul_zero]

theorem reflectedKernel_diagonal (ν x : ℝ) : reflectedKernel ν x x = 0 :=
  PrivateWeberModelKernel.kernel_diagonal ν (-x)

theorem reflectedKernel_bounds {ν X x s : ℝ} (hν : 0 < ν) (hX : 1 ≤ X)
    (hcut : 2 * ν ≤ X ^ 2) (hx : X ≤ x) (hs : X ≤ s) :
    0 ≤ reflectedKernel ν x s ∧ reflectedKernel ν x s ≤ 2 / s := by
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) (hX.trans hs)
  by_cases hxs : x ≤ s
  · have hkernel := PrivateWeberModelKernel.kernel_bounds hν hX hcut
      (neg_le_neg hxs) (neg_le_neg hx)
    simpa only [reflectedKernel, abs_neg, abs_of_nonneg hspos.le] using hkernel
  · rw [reflectedKernel_zero_of_lt ν (lt_of_not_ge hxs)]
    exact ⟨le_rfl, (div_pos (by norm_num) hspos).le⟩

theorem reflectedKernel_over_square_bounds {ν X x s : ℝ} (hν : 0 < ν) (hX : 1 ≤ X)
    (hcut : 2 * ν ≤ X ^ 2) (hx : X ≤ x) (hs : X ≤ s) :
    0 ≤ reflectedKernel ν x s / s ^ 2 ∧ reflectedKernel ν x s / s ^ 2 ≤ 2 / s ^ 3 := by
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) (hX.trans hs)
  have hk := reflectedKernel_bounds hν hX hcut hx hs
  refine ⟨div_nonneg hk.1 (sq_nonneg _), ?_⟩
  calc
    reflectedKernel ν x s / s ^ 2 ≤ (2 / s) / s ^ 2 :=
      div_le_div_of_nonneg_right hk.2 (sq_nonneg _)
    _ = 2 / s ^ 3 := by field_simp [hspos.ne']

theorem reflectedKernel_over_fourth_bounds {ν X x s : ℝ} (hν : 0 < ν) (hX : 1 ≤ X)
    (hcut : 2 * ν ≤ X ^ 2) (hx : X ≤ x) (hs : X ≤ s) :
    0 ≤ reflectedKernel ν x s / s ^ 4 ∧ reflectedKernel ν x s / s ^ 4 ≤ 2 / s ^ 5 := by
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) (hX.trans hs)
  have hk := reflectedKernel_bounds hν hX hcut hx hs
  refine ⟨div_nonneg hk.1 (pow_nonneg hspos.le _), ?_⟩
  calc
    reflectedKernel ν x s / s ^ 4 ≤ (2 / s) / s ^ 4 :=
      div_le_div_of_nonneg_right hk.2 (pow_nonneg hspos.le _)
    _ = 2 / s ^ 5 := by field_simp [hspos.ne']

@[expose] def rightRetraction (X : ℝ) : C(ℝ, Ici X) :=
  ⟨fun s => ⟨max X s, le_max_left X s⟩,
    (continuous_const.max continuous_id).subtype_mk (fun s => le_max_left X s)⟩

@[expose] noncomputable def extendRight (X : ℝ) (F : Ici X →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  F.compContinuous (rightRetraction X)

theorem extendRight_apply_of_le (X : ℝ) (F : Ici X →ᵇ ℝ) (s : ℝ) (hs : X ≤ s) :
    extendRight X F s = F ⟨s, hs⟩ := by
  change F ⟨max X s, le_max_left X s⟩ = F ⟨s, hs⟩
  congr 1
  exact Subtype.ext (max_eq_right hs)

theorem norm_extendRight_le (X : ℝ) (F : Ici X →ᵇ ℝ) : ‖extendRight X F‖ ≤ ‖F‖ :=
  BoundedContinuousFunction.norm_compContinuous_le F (rightRetraction X)

theorem extendRight_abs_le (X : ℝ) (F : Ici X →ᵇ ℝ) (s : ℝ) :
    |extendRight X F s| ≤ ‖F‖ := by
  exact (show |extendRight X F s| ≤ ‖extendRight X F‖ by
    simpa only [Real.norm_eq_abs] using (extendRight X F).norm_coe_le_norm s).trans
      (norm_extendRight_le X F)

@[expose] noncomputable def inhomogeneousValue (ν X : ℝ) (x : Ici X) : ℝ :=
  -modelCoefficient ν * (x : ℝ) ^ 2 *
    ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s / s ^ 2

@[expose] noncomputable def linearValue (ν X : ℝ) (F : Ici X →ᵇ ℝ) (x : Ici X) : ℝ :=
  -modelCoefficient ν * (x : ℝ) ^ 2 *
    ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s * extendRight X F s / s ^ 4

end GiantVortex.PrivateWeberVolterra

end
