module

public import GiantVortex.LeftlineActualModelOperatorV1
public import GiantVortex.LeftlineAffineFixedPointParameterContinuityV1
public import GiantVortex.LeftlineModelSharpRowMassV1
public import GiantVortex.LeftlineUniformModelCutoffV1
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual continuous normalized model ratio on one common fixed ray

The operator is the exact unweighted source operator. Its analytical inputs
and parameter continuity are produced in the imported actual-row proofs.
This file produces a common numerical cutoff, then the continuous family of
its actual affine fixed points and all value/norm estimates. It does not
identify that family with an ODE solution or assert a derivative identity.

There is no selected physical-family definition and no fallback value. The
only family witness is obtained from a genuine unique-existence theorem for
the actual contracting affine maps on the entire common BCF space.
-/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineModelFixedPointFamilyV1

open LeftlineModelRowsV1 LeftlineActualModelOperatorV1

/-- One actual cutoff controls the WHOLE coefficient bound, not merely each
pointwise coefficient, and contains every literal source normalized-model ray. -/
theorem exists_common_model_cutoff (νlo νhi : ℝ)
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi) :
    ∃ Y : ℝ, 1 ≤ Y ∧ 2 * νhi ≤ Y ^ 2 ∧
      coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ) ∧
      ∀ ν ∈ Icc νlo νhi,
        1 + Real.sqrt (2 * ν) +
          2 * Real.sqrt |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| ≤ Y := by
  obtain ⟨X, hX, hcutX, hκ⟩ :=
    LeftlineUniformModelCutoffV1.exists_common_cutoff_kernel_bounds νlo νhi hνlo hwindow
  let B : ℝ := coefficientBound νhi
  have hB : 0 ≤ B := coefficientBound_nonneg (hνlo.le.trans hwindow)
  let Y : ℝ := max X (2 * Real.sqrt (B + 1))
  have hXY : X ≤ Y := le_max_left _ _
  have hY : 1 ≤ Y := hX.trans hXY
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hcut : 2 * νhi ≤ Y ^ 2 :=
    hcutX.trans ((sq_le_sq₀ hXpos.le hYpos.le).2 hXY)
  have hroot : 2 * Real.sqrt (B + 1) ≤ Y := le_max_right _ _
  have hBplus : 0 ≤ B + 1 := by linarith only [hB]
  have hsq : (2 * Real.sqrt (B + 1)) ^ 2 ≤ Y ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hYpos.le).2 hroot
  have hsmall : B / Y ^ 2 ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hYpos)).2
    nlinarith only [hsq, Real.sq_sqrt hBplus]
  refine ⟨Y, hY, hcut, hsmall, ?_⟩
  intro ν hν
  exact ((hκ ν hν).1).trans hXY

/-- The actual unweighted operator has the sharp output-position bound for
EVERY BCF input. The row's actual L1 and its causal mass estimate are produced. -/
theorem abs_modelOperator_apply_le {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ) (y : Ici Y) :
    |modelOperator hνlo hwindow hY hcut ν F y| ≤
      (coefficientBound νhi / (y : ℝ) ^ 2) * ‖F‖ := by
  rw [modelOperator_apply_shifted]
  have hrow := (shiftedModelRow_integrable_and_tail hνlo hY hcut ν y).1
  have hb : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ‖shiftedModelRow ν Y y t * F (projIci Y (Y + t))‖ ≤
        |shiftedModelRow ν Y y t| * ‖F‖ := by
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
  have hi := norm_integral_le_of_norm_le (hrow.abs.mul_const ‖F‖) hb
  rw [integral_mul_const, Real.norm_eq_abs] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    (LeftlineModelSharpRowMassV1.shiftedModelRow_mass_le hνlo hY hcut ν y) (norm_nonneg F))

/-- The actual fixed-point equation and the produced quarter-norm operator
bound give the source's 4/3 and 1/3 constants by direct norm absorption. -/
theorem model_fixedPoint_norm_bounds {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ))
    (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ)
    (hF : F = 1 + modelOperator hνlo hwindow hY hcut ν F) :
    ‖F‖ ≤ (4 / 3 : ℝ) ∧ ‖F - 1‖ ≤ (1 / 3 : ℝ) := by
  have hT : ‖modelOperator hνlo hwindow hY hcut ν‖ ≤ (1 / 4 : ℝ) :=
    (norm_modelOperator_le hνlo hwindow hY hcut ν).trans hsmall
  have hone : ‖(1 : Ici Y →ᵇ ℝ)‖ ≤ (1 : ℝ) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).2
    intro y
    change ‖(1 : ℝ)‖ ≤ 1
    norm_num
  have hb : ‖F‖ ≤ 1 + ‖modelOperator hνlo hwindow hY hcut ν‖ * ‖F‖ := by
    calc
      ‖F‖ = ‖1 + modelOperator hνlo hwindow hY hcut ν F‖ := congrArg norm hF
      _ ≤ ‖(1 : Ici Y →ᵇ ℝ)‖ + ‖modelOperator hνlo hwindow hY hcut ν F‖ :=
        norm_add_le _ _
      _ ≤ _ := add_le_add hone ((modelOperator hνlo hwindow hY hcut ν).le_opNorm F)
  have hm := mul_le_mul_of_nonneg_right hT (norm_nonneg F)
  have hn : ‖F‖ ≤ (4 / 3 : ℝ) := by linarith only [hb, hm]
  have heq : F - 1 = modelOperator hνlo hwindow hY hcut ν F := by
    exact (sub_eq_iff_eq_add).2 (hF.trans (add_comm _ _))
  refine ⟨hn, ?_⟩
  calc
    ‖F - 1‖ = ‖modelOperator hνlo hwindow hY hcut ν F‖ := congrArg norm heq
    _ ≤ ‖modelOperator hνlo hwindow hY hcut ν‖ * ‖F‖ :=
      (modelOperator hνlo hwindow hY hcut ν).le_opNorm F
    _ ≤ (1 / 4 : ℝ) * (4 / 3 : ℝ) :=
      mul_le_mul hT hn (norm_nonneg F) (by norm_num)
    _ = (1 / 3 : ℝ) := by norm_num

/-- Pointwise O2 and positivity use the actual operator equation, not a
derivative inferred from a value estimate or a weighted alternative operator. -/
theorem model_fixedPoint_pointwise_bounds {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ))
    (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ)
    (hF : F = 1 + modelOperator hνlo hwindow hY hcut ν F) (y : Ici Y) :
    |F y - 1| ≤ 4 * coefficientBound νhi / (3 * (y : ℝ) ^ 2) ∧
      (2 / 3 : ℝ) ≤ F y ∧ F y ≤ (4 / 3 : ℝ) := by
  have hnorm := model_fixedPoint_norm_bounds hνlo hwindow hY hcut hsmall ν F hF
  have hB : 0 ≤ coefficientBound νhi := coefficientBound_nonneg (hνlo.le.trans hwindow)
  have heq : F - 1 = modelOperator hνlo hwindow hY hcut ν F := by
    exact (sub_eq_iff_eq_add).2 (hF.trans (add_comm _ _))
  have hvalue := congrArg (fun G : Ici Y →ᵇ ℝ => G y) heq
  change F y - 1 = modelOperator hνlo hwindow hY hcut ν F y at hvalue
  have hdev : |F y - 1| ≤ (1 / 3 : ℝ) := by
    have hp := ((F - 1).norm_coe_le_norm y).trans hnorm.2
    change ‖F y - 1‖ ≤ (1 / 3 : ℝ) at hp
    simpa only [Real.norm_eq_abs] using hp
  refine ⟨?_, ?_, ?_⟩
  · calc
      |F y - 1| = |modelOperator hνlo hwindow hY hcut ν F y| := congrArg abs hvalue
      _ ≤ (coefficientBound νhi / (y : ℝ) ^ 2) * ‖F‖ :=
        abs_modelOperator_apply_le hνlo hwindow hY hcut ν F y
      _ ≤ (coefficientBound νhi / (y : ℝ) ^ 2) * (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hnorm.1 (div_nonneg hB (sq_nonneg _))
      _ = _ := by ring
  · linarith only [(abs_le.mp hdev).1]
  · linarith only [(abs_le.mp hdev).2]

/-- Unrestricted actual BCF fixed points are unique. No decay, positivity or
continuity-in-parameter condition is needed as an extra uniqueness premise. -/
theorem model_fixedPoint_unique {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ))
    (ν : Icc νlo νhi) (F G : Ici Y →ᵇ ℝ)
    (hF : F = 1 + modelOperator hνlo hwindow hY hcut ν F)
    (hG : G = 1 + modelOperator hνlo hwindow hY hcut ν G) : F = G := by
  have hT : ‖modelOperator hνlo hwindow hY hcut ν‖ ≤ (1 / 2 : ℝ) :=
    (norm_modelOperator_le hνlo hwindow hY hcut ν).trans (hsmall.trans (by norm_num))
  have hz : ‖F - G‖ ≤ 0 := by
    simpa only [sub_self, norm_zero, zero_mul, zero_add, mul_zero] using
      LinearAffineFixedPoint.norm_sub_affine_fixedPoints_le
        (modelOperator hνlo hwindow hY hcut ν) (modelOperator hνlo hwindow hY hcut ν)
        1 1 F G hT hF hG
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

/-- The pointwise O2 bound yields the actual normalized ratio limit at
reflected infinity, with the common carrier projection removed on that tail. -/
theorem model_fixedPoint_tendsto_one {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ))
    (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ)
    (hF : F = 1 + modelOperator hνlo hwindow hY hcut ν F) :
    Tendsto (fun r : ℝ => F (projIci Y r)) atTop (𝓝 1) := by
  have hb : ∀ᶠ r : ℝ in atTop,
      ‖F (projIci Y r) - 1‖ ≤
        (4 * coefficientBound νhi / 3) * (r⁻¹) ^ 2 := by
    filter_upwards [eventually_ge_atTop Y] with r hr
    have hrMem : r ∈ Ici Y := mem_Ici.mpr hr
    have hp := congrArg Subtype.val (projIci_of_mem (a := Y) (x := r) hrMem)
    have hpoint := (model_fixedPoint_pointwise_bounds
      hνlo hwindow hY hcut hsmall ν F hF (projIci Y r)).1
    rw [hp] at hpoint
    calc
      ‖F (projIci Y r) - 1‖ = |F (projIci Y r) - 1| := Real.norm_eq_abs _
      _ ≤ 4 * coefficientBound νhi / (3 * r ^ 2) := hpoint
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]; ring
  have hlim : Tendsto (fun r : ℝ =>
      (4 * coefficientBound νhi / 3) * (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (4 * coefficientBound νhi / 3)
  have hz := squeeze_zero_norm' hb hlim
  simpa only [sub_add_cancel, zero_add] using hz.add_const (1 : ℝ)

/-- On any numerical common ray with the produced quarter bound, the true
unique affine fixed points form ONE continuous family with all source value
estimates. This is only the ratio family, before its ODE identification. -/
theorem existsUnique_continuous_model_family {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi)
    (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (hsmall : coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ)) :
    ∃! w : Icc νlo νhi → (Ici Y →ᵇ ℝ), Continuous w ∧
      (∀ ν : Icc νlo νhi, w ν = 1 + modelOperator hνlo hwindow hY hcut ν (w ν)) ∧
      (∀ ν : Icc νlo νhi,
        ‖w ν‖ ≤ (4 / 3 : ℝ) ∧ ‖w ν - 1‖ ≤ (1 / 3 : ℝ) ∧
        (∀ r : Ici Y, |w ν r - 1| ≤ 4 * coefficientBound νhi / (3 * (r : ℝ) ^ 2) ∧
          (2 / 3 : ℝ) ≤ w ν r ∧ w ν r ≤ (4 / 3 : ℝ)) ∧
        Tendsto (fun r : ℝ => w ν (projIci Y r)) atTop (𝓝 1)) ∧
      (∀ (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ),
        F = 1 + modelOperator hνlo hwindow hY hcut ν F → F = w ν) := by
  have hnorm (ν : Icc νlo νhi) :
      ‖modelOperator hνlo hwindow hY hcut ν‖ ≤ (1 / 2 : ℝ) :=
    (norm_modelOperator_le hνlo hwindow hY hcut ν).trans (hsmall.trans (by norm_num))
  obtain ⟨w, hw, hunique⟩ :=
    AffineFixedPointParameterContinuity.existsUnique_continuous_affine_fixedPoints
      (fun ν : Icc νlo νhi => modelOperator hνlo hwindow hY hcut ν)
      (continuous_modelOperator hνlo hwindow hY hcut) hnorm
      (fun _ : Icc νlo νhi => (1 : Ici Y →ᵇ ℝ)) continuous_const
  refine ⟨w, ⟨hw.2, hw.1, ?_, ?_⟩, ?_⟩
  · intro ν
    have hn := model_fixedPoint_norm_bounds hνlo hwindow hY hcut hsmall ν (w ν) (hw.1 ν)
    exact ⟨hn.1, hn.2,
      model_fixedPoint_pointwise_bounds hνlo hwindow hY hcut hsmall ν (w ν) (hw.1 ν),
      model_fixedPoint_tendsto_one hνlo hwindow hY hcut hsmall ν (w ν) (hw.1 ν)⟩
  · intro ν F hF
    exact model_fixedPoint_unique hνlo hwindow hY hcut hsmall ν F (w ν) hF (hw.1 ν)
  · intro z hz
    exact hunique z ⟨hz.2.1, hz.1⟩

/-- One cutoff is chosen BEFORE all parameters, and then the actual normalized
ratio family is constructed on that one ray. No global B/Y² bound, family,
fixed point, operator continuity or ODE statement is assumed. -/
theorem exists_common_continuous_model_family (νlo νhi : ℝ)
    (hνlo : 0 < νlo) (hwindow : νlo ≤ νhi) :
    ∃ (Y : ℝ) (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2),
      coefficientBound νhi / Y ^ 2 ≤ (1 / 4 : ℝ) ∧
      (∀ ν ∈ Icc νlo νhi,
        1 + Real.sqrt (2 * ν) +
          2 * Real.sqrt |((ν - 1) / 2) * (((ν - 1) / 2) - 1)| ≤ Y) ∧
      ∃! w : Icc νlo νhi → (Ici Y →ᵇ ℝ), Continuous w ∧
        (∀ ν : Icc νlo νhi, w ν = 1 + modelOperator hνlo hwindow hY hcut ν (w ν)) ∧
        (∀ ν : Icc νlo νhi,
          ‖w ν‖ ≤ (4 / 3 : ℝ) ∧ ‖w ν - 1‖ ≤ (1 / 3 : ℝ) ∧
          (∀ r : Ici Y, |w ν r - 1| ≤ 4 * coefficientBound νhi / (3 * (r : ℝ) ^ 2) ∧
            (2 / 3 : ℝ) ≤ w ν r ∧ w ν r ≤ (4 / 3 : ℝ)) ∧
          Tendsto (fun r : ℝ => w ν (projIci Y r)) atTop (𝓝 1)) ∧
        (∀ (ν : Icc νlo νhi) (F : Ici Y →ᵇ ℝ),
          F = 1 + modelOperator hνlo hwindow hY hcut ν F → F = w ν) := by
  obtain ⟨Y, hY, hcut, hsmall, hκ⟩ := exists_common_model_cutoff νlo νhi hνlo hwindow
  exact ⟨Y, hY, hcut, hsmall, hκ,
    existsUnique_continuous_model_family hνlo hwindow hY hcut hsmall⟩

end GiantVortex.LeftlineModelFixedPointFamilyV1

end
