module

public import GiantVortex.PrivateWeberModelKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One common Weber model cutoff on a positive compact window

This ordinary numerical helper chooses its cutoff before all parameters.
The exponent and scalar coefficient are literal, and the kernel is the
existing actual finite-interval Weber kernel. No model state is assumed.
-/

public section

open Set

namespace GiantVortex.LeftlineUniformModelCutoffV1

/-- One cutoff contains every literal normalized-model ray, makes every
coefficient uniformly small, and gives the actual uniform model kernel bound. -/
theorem exists_common_cutoff_kernel_bounds
    (νlo νhi : ℝ) (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi) :
    ∃ X : ℝ, 1 ≤ X ∧ 2 * νhi ≤ X ^ 2 ∧
      ∀ ν ∈ Icc νlo νhi,
        (1 + Real.sqrt (2 * ν) +
          2 * Real.sqrt |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| ≤ X) ∧
        |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| / X ^ 2 ≤ (1 / 4 : ℝ) ∧
        ∀ t x : ℝ, t ≤ x → x ≤ -X →
          0 ≤ PrivateWeberModelKernel.kernel ν x t ∧
            PrivateWeberModelKernel.kernel ν x t ≤ 2 / |t| := by
  have hνhi : 0 < νhi := hνlo.trans_le hwindow
  let C : ℝ := (νhi + 1) * (νhi + 3)
  have hC : 0 ≤ C := by
    exact mul_nonneg (by linarith only [hνhi]) (by linarith only [hνhi])
  let X : ℝ := 1 + Real.sqrt (2 * νhi) + Real.sqrt C
  have hrν : 0 ≤ Real.sqrt (2 * νhi) := Real.sqrt_nonneg _
  have hrC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  have hX : 1 ≤ X := by
    dsimp only [X]
    linarith only [hrν, hrC]
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hrνX : Real.sqrt (2 * νhi) ≤ X := by
    dsimp only [X]
    linarith only [hrC]
  have hrCX : Real.sqrt C ≤ X := by
    dsimp only [X]
    linarith only [hrν]
  have hcut : 2 * νhi ≤ X ^ 2 := by
    calc
      2 * νhi = Real.sqrt (2 * νhi) ^ 2 :=
        (Real.sq_sqrt (mul_nonneg (by norm_num) hνhi.le)).symm
      _ ≤ X ^ 2 := (sq_le_sq₀ hrν hXpos.le).2 hrνX
  have hCX : C ≤ X ^ 2 := by
    calc
      C = Real.sqrt C ^ 2 := (Real.sq_sqrt hC).symm
      _ ≤ X ^ 2 := (sq_le_sq₀ hrC hXpos.le).2 hrCX
  refine ⟨X, hX, hcut, ?_⟩
  intro ν hν
  have hνpos : 0 < ν := hνlo.trans_le hν.1
  have habs1 : |ν - 1| ≤ νhi + 1 := by
    exact abs_le.mpr ⟨by linarith only [hνpos, hνhi], by linarith only [hν.2]⟩
  have habs3 : |ν - 3| ≤ νhi + 3 := by
    exact abs_le.mpr ⟨by linarith only [hνpos, hνhi], by linarith only [hν.2]⟩
  have hprod : |ν - 1| * |ν - 3| ≤ C := by
    exact mul_le_mul habs1 habs3 (abs_nonneg _) (by linarith only [hνhi])
  have hcoefeq : |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| =
      |ν - 1| * |ν - 3| / 4 := by
    rw [show ((ν - 1) / 2) * (((ν - 1) / 2) - 1) = (ν - 1) * (ν - 3) / 4 by ring,
      abs_div, abs_mul]
    norm_num
  have hcoef : |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| ≤ C / 4 := by
    rw [hcoefeq]
    linarith only [hprod]
  have hrootν : Real.sqrt (2 * ν) ≤ Real.sqrt (2 * νhi) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν.2 (by norm_num))
  have hrootcoef : 2 * Real.sqrt |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| ≤
      Real.sqrt C := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hrC).1
    nlinarith only [Real.sq_sqrt (abs_nonneg (((ν - 1) / 2) * (((ν - 1) / 2) - 1))),
      Real.sq_sqrt hC, hcoef]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [X]
    linarith only [hrootν, hrootcoef]
  · apply (div_le_iff₀ (sq_pos_of_pos hXpos)).2
    linarith only [hcoef, hCX]
  · intro t x htx hx
    exact PrivateWeberModelKernel.kernel_bounds hνpos hX
      (by linarith only [hν.2, hcut]) htx hx

end GiantVortex.LeftlineUniformModelCutoffV1

end
