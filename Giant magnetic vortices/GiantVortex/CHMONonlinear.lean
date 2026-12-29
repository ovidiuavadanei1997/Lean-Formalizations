module

public import GiantVortex.CHMOWeightedGreen
public import GiantVortex.CHMOPolynomialBounds
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual normalized nonlinear CHMO left-tail map

The map below acts on pairs of bounded continuous functions on the true
half-line. Its estimates are derived from the checked Green operator and
polynomial bounds. No global interface or shooting existence is asserted.
-/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace GiantVortex.CHMO

/-- The literal normalized nonlinear correction in the left Volterra system. -/
@[expose] noncomputable def nonlinearCorrection (κ X : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ) :=
  ⟨κ ^ 2 •
    (weightedGreen α.property.1 (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2) +
      weightedGreen α.property.1 (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3) +
      weightedGreen α.property.1 α.property.2 (z.2 ^ 2) +
      weightedGreen α.property.1 (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2)),
    weightedGreen (by norm_num : (0 : ℝ) < 1) (by linarith [α.property.1] : (1 : ℝ) < 1 + α)
        ((2 : ℝ) • (z.1 * z.2)) +
      weightedGreen (by norm_num : (0 : ℝ) < 1) (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α)
        (z.1 ^ 2 * z.2)⟩

/-- Scalar component of the explicit contraction estimate. -/
@[expose] noncomputable def scalarContractionBound (κ M X : ℝ) (α : Ioo (0 : ℝ) 2) : ℝ :=
  2 * κ ^ 2 * M / (α : ℝ) ^ 2 * Real.exp ((α : ℝ) * X) +
    3 * κ ^ 2 * M ^ 2 / (8 * (α : ℝ) ^ 2) * Real.exp (2 * α * X) +
    2 * κ ^ 2 * M / (4 - (α : ℝ) ^ 2) * Real.exp ((2 - α) * X) +
    3 * κ ^ 2 * M ^ 2 / (4 + 4 * α) * Real.exp (2 * X)

/-- Magnetic component of the explicit contraction estimate. -/
@[expose] noncomputable def gaugeContractionBound (M X : ℝ) (α : Ioo (0 : ℝ) 2) : ℝ :=
  4 * M / ((α : ℝ) * (α + 2)) * Real.exp ((α : ℝ) * X) +
    3 * M ^ 2 / (4 * α * (1 + α)) * Real.exp (2 * α * X)

theorem nonlinearCorrection_zero (κ X : ℝ) (α : Ioo (0 : ℝ) 2) :
    nonlinearCorrection κ X α 0 = 0 := by
  simp only [nonlinearCorrection, Prod.fst_zero, Prod.snd_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), mul_zero, smul_zero, map_zero, add_zero, Prod.mk_zero_zero]

private theorem green_difference_bound {q p X A : ℝ}
    (hq : 0 < q) (hqp : q < p) {f g : Iic X →ᵇ ℝ} (hfg : ‖f - g‖ ≤ A) :
    ‖weightedGreen hq hqp f - weightedGreen hq hqp g‖ ≤
      (Real.exp ((p - q) * X) / (p ^ 2 - q ^ 2)) * A := by
  rw [← map_sub]
  exact (weightedGreen hq hqp).le_of_opNorm_le_of_le (norm_weightedGreen_le hq hqp) hfg

private theorem three_smul_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {A : ℝ} (h : ‖u - v‖ ≤ A) : ‖(3 : ℝ) • u - (3 : ℝ) • v‖ ≤ 3 * A := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private theorem two_smul_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {A : ℝ} (h : ‖u - v‖ ≤ A) : ‖(2 : ℝ) • u - (2 : ℝ) • v‖ ≤ 2 * A := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The scalar Lipschitz bound is produced by the actual four Green terms. -/
theorem nonlinearCorrection_fst_difference_le {κ M X : ℝ} (α : Ioo (0 : ℝ) 2)
    {z w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖(nonlinearCorrection κ X α z).1 - (nonlinearCorrection κ X α w).1‖ ≤
      scalarContractionBound κ M X α * ‖z - w‖ := by
  have ha : (0 : ℝ) < α := α.property.1
  have ha₂ : (α : ℝ) < 2 := α.property.2
  have hz₁ := (norm_fst_le z).trans hz
  have hz₂ := (norm_snd_le z).trans hz
  have hw₁ := (norm_fst_le w).trans hw
  have hw₂ := (norm_snd_le w).trans hw
  have hd₁ : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
  have hd₂ : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have h₁ := green_difference_bound ha (by linarith : (α : ℝ) < 2 * α)
    (three_smul_difference (CHMOPolynomial.square_difference_le hz₁ hw₁ hd₁))
  have h₂ := green_difference_bound ha (by linarith : (α : ℝ) < 3 * α)
    (CHMOPolynomial.cube_difference_le hz₁ hw₁ hd₁)
  have h₃ := green_difference_bound ha ha₂ (CHMOPolynomial.square_difference_le hz₂ hw₂ hd₂)
  have h₄ := green_difference_bound ha (by linarith : (α : ℝ) < 2 + α)
    (CHMOPolynomial.mul_square_difference_le hz₁ hz₂ hw₂ hd₁ hd₂)
  change ‖κ ^ 2 • (_ + _ + _ + _) - κ ^ 2 • (_ + _ + _ + _)‖ ≤ _
  erw [← smul_sub (κ ^ 2 : ℝ), norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg κ),
    add_sub_add_comm, add_sub_add_comm, add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃) h₄)
    (sq_nonneg κ)).trans_eq ?_
  unfold scalarContractionBound
  rw [show 2 * (α : ℝ) - α = α by ring,
    show 3 * (α : ℝ) - α = 2 * α by ring,
    show 2 + (α : ℝ) - α = 2 by ring,
    show (2 * (α : ℝ)) ^ 2 - (α : ℝ) ^ 2 = 3 * (α : ℝ) ^ 2 by ring,
    show (3 * (α : ℝ)) ^ 2 - (α : ℝ) ^ 2 = 8 * (α : ℝ) ^ 2 by ring,
    show (2 + (α : ℝ)) ^ 2 - (α : ℝ) ^ 2 = 4 + 4 * (α : ℝ) by ring]
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have h₃d : 0 < 4 - (α : ℝ) ^ 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using weightedGreen_gap_pos ha ha₂
  have h₄d : 0 < 4 + 4 * (α : ℝ) := by linarith
  field_simp [ne_of_gt ha, ne_of_gt h₃d, ne_of_gt h₄d]

/-- The gauge Lipschitz bound is produced by its two actual Green terms. -/
theorem nonlinearCorrection_snd_difference_le {κ M X : ℝ} (α : Ioo (0 : ℝ) 2)
    {z w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖(nonlinearCorrection κ X α z).2 - (nonlinearCorrection κ X α w).2‖ ≤
      gaugeContractionBound M X α * ‖z - w‖ := by
  have ha : (0 : ℝ) < α := α.property.1
  have hz₁ := (norm_fst_le z).trans hz
  have hz₂ := (norm_snd_le z).trans hz
  have hw₁ := (norm_fst_le w).trans hw
  have hw₂ := (norm_snd_le w).trans hw
  have hd₁ : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
  have hd₂ : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have h₁ := green_difference_bound (by norm_num : (0 : ℝ) < 1)
    (by linarith : (1 : ℝ) < 1 + α)
    (two_smul_difference (CHMOPolynomial.product_difference_le hz₁ hw₂ hd₁ hd₂))
  have h₂ := green_difference_bound (by norm_num : (0 : ℝ) < 1)
    (by linarith : (1 : ℝ) < 1 + 2 * α)
    (CHMOPolynomial.square_mul_difference_le hz₁ hz₂ hw₁ hd₁ hd₂)
  change ‖(_ + _) - (_ + _)‖ ≤ _
  calc
    ‖(_ + _) - (_ + _)‖ ≤
      (Real.exp (((1 + α) - 1) * X) / ((1 + α) ^ 2 - (1 : ℝ) ^ 2)) *
        (2 * (2 * M * ‖z - w‖)) +
      (Real.exp (((1 + 2 * α) - 1) * X) / ((1 + 2 * α) ^ 2 - (1 : ℝ) ^ 2)) *
        (3 * M ^ 2 * ‖z - w‖) := by
      rw [add_sub_add_comm]
      exact norm_add_le_of_le h₁ h₂
    _ = _ := by
      unfold gaugeContractionBound
      rw [show 1 + (α : ℝ) - 1 = α by ring,
        show 1 + 2 * (α : ℝ) - 1 = 2 * α by ring]
      rw [show (1 + (α : ℝ)) ^ 2 - (1 : ℝ) ^ 2 = (α : ℝ) * (α + 2) by ring,
        show (1 + 2 * (α : ℝ)) ^ 2 - (1 : ℝ) ^ 2 = 4 * (α : ℝ) * (1 + α) by ring]
      ring

/-- Joint difference bound on the product norm ball, with no assumed
Lipschitz estimate. -/
theorem nonlinearCorrection_difference_le {κ M X : ℝ} (α : Ioo (0 : ℝ) 2)
    {z w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖nonlinearCorrection κ X α z - nonlinearCorrection κ X α w‖ ≤
      max (scalarContractionBound κ M X α) (gaugeContractionBound M X α) * ‖z - w‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact (nonlinearCorrection_fst_difference_le α hz hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (nonlinearCorrection_snd_difference_le α hz hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private theorem tendsto_exp_rate_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℝ => Real.exp (r * X)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).2 tendsto_id)

theorem scalarContractionBound_tendsto_zero (κ M : ℝ) (α : Ioo (0 : ℝ) 2) :
    Tendsto (fun X => scalarContractionBound κ M X α) atBot (𝓝 0) := by
  have ha : (0 : ℝ) < α := α.property.1
  have ha₂ : (α : ℝ) < 2 := α.property.2
  unfold scalarContractionBound
  convert (((tendsto_exp_rate_atBot ha).const_mul (2 * κ ^ 2 * M / (α : ℝ) ^ 2)).add
    ((tendsto_exp_rate_atBot (by linarith : 0 < 2 * (α : ℝ))).const_mul
      (3 * κ ^ 2 * M ^ 2 / (8 * (α : ℝ) ^ 2)))).add
    ((tendsto_exp_rate_atBot (by linarith : 0 < 2 - (α : ℝ))).const_mul
      (2 * κ ^ 2 * M / (4 - (α : ℝ) ^ 2))) |>.add
    ((tendsto_exp_rate_atBot (by norm_num : (0 : ℝ) < 2)).const_mul
      (3 * κ ^ 2 * M ^ 2 / (4 + 4 * (α : ℝ)))) using 1
  norm_num

theorem gaugeContractionBound_tendsto_zero (M : ℝ) (α : Ioo (0 : ℝ) 2) :
    Tendsto (fun X => gaugeContractionBound M X α) atBot (𝓝 0) := by
  have ha : (0 : ℝ) < α := α.property.1
  unfold gaugeContractionBound
  convert ((tendsto_exp_rate_atBot ha).const_mul (4 * M / ((α : ℝ) * (α + 2)))).add
    ((tendsto_exp_rate_atBot (by linarith : 0 < 2 * (α : ℝ))).const_mul
      (3 * M ^ 2 / (4 * α * (1 + (α : ℝ))))) using 1
  norm_num

/-- A common genuinely negative cutoff makes both calculated constants
strictly smaller than one half. -/
theorem exists_negative_contraction_cutoff (κ M : ℝ) (α : Ioo (0 : ℝ) 2) :
    ∃ X < (0 : ℝ), scalarContractionBound κ M X α < 1 / 2 ∧
      gaugeContractionBound M X α < 1 / 2 := by
  have hφ := (tendsto_order.1 (scalarContractionBound_tendsto_zero κ M α)).2
    (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hA := (tendsto_order.1 (gaugeContractionBound_tendsto_zero M α)).2
    (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hneg : ∀ᶠ X : ℝ in atBot, X < 0 := Iio_mem_atBot 0
  obtain ⟨X, hX, hφX, hAX⟩ := (hneg.and (hφ.and hA)).exists
  exact ⟨X, hX, hφX, hAX⟩

/-- At a cutoff where the calculated constants are at most one half, the
actual integral map has exactly one fixed point in the radius-`M` ball. -/
theorem exists_unique_normalized_fixedPoint {κ M X : ℝ} (α : Ioo (0 : ℝ) 2)
    (hM : 0 < M) (hφ : scalarContractionBound κ M X α ≤ 1 / 2)
    (hA : gaugeContractionBound M X α ≤ 1 / 2) (F G : ℝ)
    (hFG : max |F| |G| ≤ M / 2) :
    ∃! z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ),
      ‖z‖ ≤ M ∧ z =
        (BoundedContinuousFunction.const (Iic X) F, BoundedContinuousFunction.const (Iic X) G) +
          nonlinearCorrection κ X α z := by
  let E := (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)
  let c : E :=
    (BoundedContinuousFunction.const (Iic X) F, BoundedContinuousFunction.const (Iic X) G)
  let T : E → E := fun z => c + nonlinearCorrection κ X α z
  have hc : ‖c‖ ≤ M / 2 := by
    rw [Prod.norm_def]
    apply max_le
    · calc
        ‖BoundedContinuousFunction.const (Iic X) F‖ ≤ ‖F‖ :=
          BoundedContinuousFunction.norm_const_le F
        _ = |F| := Real.norm_eq_abs F
        _ ≤ M / 2 := (le_max_left |F| |G|).trans hFG
    · calc
        ‖BoundedContinuousFunction.const (Iic X) G‖ ≤ ‖G‖ :=
          BoundedContinuousFunction.norm_const_le G
        _ = |G| := Real.norm_eq_abs G
        _ ≤ M / 2 := (le_max_right |F| |G|).trans hFG
  have hhalf {z w : E} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
      ‖nonlinearCorrection κ X α z - nonlinearCorrection κ X α w‖ ≤ (1 / 2) * ‖z - w‖ :=
    (nonlinearCorrection_difference_le α hz hw).trans
      (mul_le_mul_of_nonneg_right (max_le hφ hA) (norm_nonneg _))
  have hmaps : MapsTo T (Metric.closedBall (0 : E) M) (Metric.closedBall (0 : E) M) := by
    intro z hz
    have hz' : ‖z‖ ≤ M := mem_closedBall_zero_iff.mp hz
    have hn := hhalf hz' (by simpa only [norm_zero] using hM.le : ‖(0 : E)‖ ≤ M)
    simp only [nonlinearCorrection_zero, sub_zero] at hn
    apply mem_closedBall_zero_iff.mpr
    have hsmall := hn.trans (mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 1 / 2))
    exact (norm_add_le_of_le hc hsmall).trans (by linarith)
  have hcon : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict T (Metric.closedBall (0 : E) M) (Metric.closedBall (0 : E) M)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    change dist (T z.val) (T w.val) ≤ (1 / 2 : ℝ) * dist z.val w.val
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [T]
    rw [add_sub_add_left_eq_sub]
    exact hhalf (mem_closedBall_zero_iff.mp z.property) (mem_closedBall_zero_iff.mp w.property)
  obtain ⟨z, hz, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcon
    (x := (0 : E)) (mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hM.le))
    (edist_ne_top _ _)
  refine ⟨z, ⟨mem_closedBall_zero_iff.mp hz, hfix.symm⟩, ?_⟩
  intro w hw
  have hw' : w ∈ Metric.closedBall (0 : E) M := mem_closedBall_zero_iff.mpr hw.1
  have hzfix : Function.IsFixedPt
      (hmaps.restrict T (Metric.closedBall (0 : E) M) (Metric.closedBall (0 : E) M)) ⟨z, hz⟩ :=
    Subtype.ext hfix
  have hwfix : Function.IsFixedPt
      (hmaps.restrict T (Metric.closedBall (0 : E) M) (Metric.closedBall (0 : E) M)) ⟨w, hw'⟩ :=
    Subtype.ext hw.2.symm
  exact congrArg Subtype.val (hcon.fixedPoint_unique' hwfix hzfix)

/-- The cutoff is produced from the explicit exponential rates. Thus every
bounded coefficient pair has an actual unique weighted Volterra fixed point,
without assuming any contraction estimate or solution existence. -/
theorem exists_negative_cutoff_fixedPoints (κ M : ℝ) (α : Ioo (0 : ℝ) 2) (hM : 0 < M) :
    ∃ X < (0 : ℝ), ∀ F G : ℝ, max |F| |G| ≤ M / 2 →
      ∃! z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ),
        ‖z‖ ≤ M ∧ z =
          (BoundedContinuousFunction.const (Iic X) F, BoundedContinuousFunction.const (Iic X) G) +
            nonlinearCorrection κ X α z := by
  obtain ⟨X, hX, hφ, hA⟩ := exists_negative_contraction_cutoff κ M α
  exact ⟨X, hX, fun F G hFG => exists_unique_normalized_fixedPoint α hM hφ.le hA.le F G hFG⟩

/-- Actual fixed points in the common contraction ball vary Lipschitz
continuously with their coefficient pairs. This comparison makes no choice
of a germ and assumes no parameter-continuity statement. -/
theorem normalized_fixedPoint_parameter_difference_le {κ M X F G F' G' : ℝ}
    (α : Ioo (0 : ℝ) 2) (hφ : scalarContractionBound κ M X α ≤ 1 / 2)
    (hA : gaugeContractionBound M X α ≤ 1 / 2)
    {z w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M)
    (hzfix : z =
      (BoundedContinuousFunction.const (Iic X) F, BoundedContinuousFunction.const (Iic X) G) +
        nonlinearCorrection κ X α z)
    (hwfix : w =
      (BoundedContinuousFunction.const (Iic X) F', BoundedContinuousFunction.const (Iic X) G') +
        nonlinearCorrection κ X α w) :
    ‖z - w‖ ≤ 2 * max |F - F'| |G - G'| := by
  let E := (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)
  let c : E :=
    (BoundedContinuousFunction.const (Iic X) F, BoundedContinuousFunction.const (Iic X) G)
  let c' : E :=
    (BoundedContinuousFunction.const (Iic X) F', BoundedContinuousFunction.const (Iic X) G')
  have hcf : BoundedContinuousFunction.const (Iic X) F -
      BoundedContinuousFunction.const (Iic X) F' =
      BoundedContinuousFunction.const (Iic X) (F - F') := by
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  have hcg : BoundedContinuousFunction.const (Iic X) G -
      BoundedContinuousFunction.const (Iic X) G' =
      BoundedContinuousFunction.const (Iic X) (G - G') := by
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  have hc : ‖c - c'‖ ≤ max |F - F'| |G - G'| := by
    rw [Prod.norm_def]
    change max ‖BoundedContinuousFunction.const (Iic X) F -
      BoundedContinuousFunction.const (Iic X) F'‖
      ‖BoundedContinuousFunction.const (Iic X) G -
        BoundedContinuousFunction.const (Iic X) G'‖ ≤ _
    rw [hcf, hcg]
    apply max_le
    · exact (BoundedContinuousFunction.norm_const_le (F - F')).trans
        (by simpa only [Real.norm_eq_abs] using le_max_left |F - F'| |G - G'|)
    · exact (BoundedContinuousFunction.norm_const_le (G - G')).trans
        (by simpa only [Real.norm_eq_abs] using le_max_right |F - F'| |G - G'|)
  have hn := (nonlinearCorrection_difference_le α hz hw).trans
    (mul_le_mul_of_nonneg_right (max_le hφ hA) (norm_nonneg _))
  have heq : z - w = (c - c') +
      (nonlinearCorrection κ X α z - nonlinearCorrection κ X α w) := by
    calc
      z - w = (c + nonlinearCorrection κ X α z) -
          (c' + nonlinearCorrection κ X α w) := congrArg₂ (fun u v : E => u - v) hzfix hwfix
      _ = _ := add_sub_add_comm _ _ _ _
  have hd := norm_add_le_of_le hc hn
  rw [← heq] at hd
  linarith only [hd]

end GiantVortex.CHMO

end
