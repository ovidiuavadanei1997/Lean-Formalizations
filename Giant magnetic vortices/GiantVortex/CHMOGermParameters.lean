module

public import GiantVortex.CHMOLeftGerm
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameter bounds for actual reconstructed CHMO Cauchy data

All four data are evaluated at the same cutoff. Velocity estimates come from
the actual convergent cosh integrals and polynomial difference bounds, and
the fixed-point parameter estimate supplies the normalized profile comparison.
This module makes no continuation or shooting assertion.
-/

public section

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CHMO

/-- The explicit finite companion-kernel coefficient. -/
@[expose] noncomputable def greenVelocityBound (q p x : ℝ) : ℝ :=
  |p * Real.exp (p * x) / (p ^ 2 - q ^ 2)|

/-- Additivity of the actual convergent cosh response. -/
theorem greenVelocity_add {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (f g : Iic X →ᵇ ℝ) (x : ℝ) :
    greenVelocity hq hqp (f + g) x =
      greenVelocity hq hqp f x + greenVelocity hq hqp g x := by
  have hf := integrableOn_greenVelocity_integrand hq hqp f x
  have hg := integrableOn_greenVelocity_integrand hq hqp g x
  have he (t : ℝ) : extendLeft X (f + g) t = extendLeft X f t + extendLeft X g t := rfl
  rw [greenVelocity_eq_integral_cosh, greenVelocity_eq_integral_cosh,
    greenVelocity_eq_integral_cosh]
  simp_rw [greenForcing, he, mul_add]
  exact integral_add hf hg

/-- Subtraction commutes with the actual convergent cosh response. -/
theorem greenVelocity_sub {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (f g : Iic X →ᵇ ℝ) (x : ℝ) :
    greenVelocity hq hqp (f - g) x =
      greenVelocity hq hqp f x - greenVelocity hq hqp g x := by
  have hf := integrableOn_greenVelocity_integrand hq hqp f x
  have hg := integrableOn_greenVelocity_integrand hq hqp g x
  have he (t : ℝ) : extendLeft X (f - g) t = extendLeft X f t - extendLeft X g t := rfl
  rw [greenVelocity_eq_integral_cosh, greenVelocity_eq_integral_cosh,
    greenVelocity_eq_integral_cosh]
  have heq : (fun t : ℝ => Real.cosh (q * (x - t)) * greenForcing p X (f - g) t) =
      (fun t : ℝ => Real.cosh (q * (x - t)) * greenForcing p X f t -
        Real.cosh (q * (x - t)) * greenForcing p X g t) := by
    funext t
    unfold greenForcing
    rw [he]
    ring
  rw [heq]
  exact integral_sub hf hg

/-- Scalar multiplication commutes with the actual cosh response. -/
theorem greenVelocity_smul {q p X : ℝ} (hq : 0 < q) (hqp : q < p)
    (c : ℝ) (f : Iic X →ᵇ ℝ) (x : ℝ) :
    greenVelocity hq hqp (c • f) x = c * greenVelocity hq hqp f x := by
  have he (t : ℝ) : extendLeft X (c • f) t = c * extendLeft X f t := rfl
  rw [greenVelocity_eq_integral_cosh, greenVelocity_eq_integral_cosh]
  have heq : (fun t : ℝ => Real.cosh (q * (x - t)) * greenForcing p X (c • f) t) =
      (fun t : ℝ => c * (Real.cosh (q * (x - t)) * greenForcing p X f t)) := by
    funext t
    rw [greenForcing, he, greenForcing]
    ring
  rw [heq, integral_const_mul]

/-- The companion-kernel norm estimate is a genuine linear difference bound. -/
theorem greenVelocity_difference_le {q p X D : ℝ} (hq : 0 < q) (hqp : q < p)
    {f g : Iic X →ᵇ ℝ} (hfg : ‖f - g‖ ≤ D) (x : ℝ) :
    ‖greenVelocity hq hqp f x - greenVelocity hq hqp g x‖ ≤
      greenVelocityBound q p x * D := by
  rw [← greenVelocity_sub]
  calc
    ‖greenVelocity hq hqp (f - g) x‖ ≤
        p * ‖f - g‖ * Real.exp (p * x) / (p ^ 2 - q ^ 2) := by
      simpa only [Real.norm_eq_abs] using abs_greenVelocity_le hq hqp (f - g) x
    _ = (p * Real.exp (p * x) / (p ^ 2 - q ^ 2)) * ‖f - g‖ := by ring
    _ ≤ greenVelocityBound q p x * ‖f - g‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ greenVelocityBound q p x * D :=
      mul_le_mul_of_nonneg_left hfg (abs_nonneg _)

/-- Explicit scalar velocity correction bound on a normalized radius ball. -/
@[expose] noncomputable def scalarVelocityCorrectionBound (κ M x : ℝ)
    (α : Ioo (0 : ℝ) 2) : ℝ :=
  κ ^ 2 *
    (greenVelocityBound α (2 * α) x * (6 * |M|) +
      greenVelocityBound α (3 * α) x * (3 * M ^ 2) +
      greenVelocityBound α 2 x * (2 * |M|) +
      greenVelocityBound α (2 + α) x * (3 * M ^ 2))

/-- Explicit magnetic velocity correction bound on the same ball. -/
@[expose] noncomputable def gaugeVelocityCorrectionBound (M x : ℝ)
    (α : Ioo (0 : ℝ) 2) : ℝ :=
  greenVelocityBound 1 (1 + α) x * (4 * |M|) +
    greenVelocityBound 1 (1 + 2 * α) x * (3 * M ^ 2)

/-- A literal common constant for all four Cauchy data at the cutoff. -/
@[expose] noncomputable def cauchyDataLipschitzBound (κ M X : ℝ)
    (α : Ioo (0 : ℝ) 2) : ℝ :=
  2 * Real.exp ((α : ℝ) * X) + 2 * Real.exp X +
    (|(α : ℝ)| * Real.exp ((α : ℝ) * X) + 2 * scalarVelocityCorrectionBound κ M X α) +
    (Real.exp X + 2 * gaugeVelocityCorrectionBound M X α)

theorem scalarVelocityCorrectionBound_nonneg (κ M x : ℝ) (α : Ioo (0 : ℝ) 2) :
    0 ≤ scalarVelocityCorrectionBound κ M x α := by
  unfold scalarVelocityCorrectionBound greenVelocityBound
  positivity

theorem gaugeVelocityCorrectionBound_nonneg (M x : ℝ) (α : Ioo (0 : ℝ) 2) :
    0 ≤ gaugeVelocityCorrectionBound M x α := by
  unfold gaugeVelocityCorrectionBound greenVelocityBound
  positivity

theorem cauchyDataLipschitzBound_nonneg (κ M X : ℝ) (α : Ioo (0 : ℝ) 2) :
    0 ≤ cauchyDataLipschitzBound κ M X α := by
  unfold cauchyDataLipschitzBound
  have hs := scalarVelocityCorrectionBound_nonneg κ M X α
  have hg := gaugeVelocityCorrectionBound_nonneg M X α
  positivity

private theorem smul_difference_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {B : ℝ} (c : ℝ) (huv : ‖u - v‖ ≤ B) :
    ‖c • u - c • v‖ ≤ |c| * B := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left huv (abs_nonneg c)

/-- The actual scalar reconstruction velocities vary by the calculated
linear parameter term and the actual polynomial/Green correction estimate. -/
theorem scalarReconstructionVelocity_difference_le {κ M X F F' : ℝ}
    (α : Ioo (0 : ℝ) 2) {z w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)}
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (x : ℝ) :
    ‖scalarReconstructionVelocity κ α z F x - scalarReconstructionVelocity κ α w F' x‖ ≤
      |(α : ℝ)| * Real.exp ((α : ℝ) * x) * |F - F'| +
        scalarVelocityCorrectionBound κ M x α * ‖z - w‖ := by
  have ha := α.property.1
  have hz₁ := (norm_fst_le z).trans hz
  have hz₂ := (norm_snd_le z).trans hz
  have hw₁ := (norm_fst_le w).trans hw
  have hw₂ := (norm_snd_le w).trans hw
  have hd₁ : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
  have hd₂ : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  have h₁ := greenVelocity_difference_le ha (by linarith : (α : ℝ) < 2 * α)
    (smul_difference_bound 3 (CHMOPolynomial.square_difference_le hz₁ hw₁ hd₁)) x
  have h₂ := greenVelocity_difference_le ha (by linarith : (α : ℝ) < 3 * α)
    (CHMOPolynomial.cube_difference_le hz₁ hw₁ hd₁) x
  have h₃ := greenVelocity_difference_le ha α.property.2
    (CHMOPolynomial.square_difference_le hz₂ hw₂ hd₂) x
  have h₄ := greenVelocity_difference_le ha (by linarith : (α : ℝ) < 2 + α)
    (CHMOPolynomial.mul_square_difference_le hz₁ hz₂ hw₂ hd₁ hd₂) x
  have hlinear : ‖((α : ℝ) * F) * Real.exp ((α : ℝ) * x) -
      ((α : ℝ) * F') * Real.exp ((α : ℝ) * x)‖ =
        |(α : ℝ)| * Real.exp ((α : ℝ) * x) * |F - F'| := by
    rw [show ((α : ℝ) * F) * Real.exp ((α : ℝ) * x) -
        ((α : ℝ) * F') * Real.exp ((α : ℝ) * x) =
        (α : ℝ) * (F - F') * Real.exp ((α : ℝ) * x) by ring]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    ring
  unfold scalarReconstructionVelocity
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  rw [hlinear, ← mul_sub, norm_mul, Real.norm_eq_abs (κ ^ 2),
    abs_of_nonneg (sq_nonneg κ), add_sub_add_comm, add_sub_add_comm, add_sub_add_comm]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃) h₄)
    (sq_nonneg κ)).trans_eq ?_
  unfold scalarVelocityCorrectionBound
  rw [abs_of_nonneg hM]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  ring

/-- The actual gauge reconstruction velocities satisfy their calculated
parameter and correction estimate. -/
theorem gaugeReconstructionVelocity_difference_le {M X G G' : ℝ}
    (α : Ioo (0 : ℝ) 2) {z w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)}
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (x : ℝ) :
    ‖gaugeReconstructionVelocity α z G x - gaugeReconstructionVelocity α w G' x‖ ≤
      Real.exp x * |G - G'| + gaugeVelocityCorrectionBound M x α * ‖z - w‖ := by
  have ha := α.property.1
  have hz₁ := (norm_fst_le z).trans hz
  have hz₂ := (norm_snd_le z).trans hz
  have hw₁ := (norm_fst_le w).trans hw
  have hw₂ := (norm_snd_le w).trans hw
  have hd₁ : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
  have hd₂ : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  have h₁ := greenVelocity_difference_le (by norm_num : (0 : ℝ) < 1)
    (by linarith : (1 : ℝ) < 1 + α)
    (smul_difference_bound 2 (CHMOPolynomial.product_difference_le hz₁ hw₂ hd₁ hd₂)) x
  have h₂ := greenVelocity_difference_le (by norm_num : (0 : ℝ) < 1)
    (by linarith : (1 : ℝ) < 1 + 2 * α)
    (CHMOPolynomial.square_mul_difference_le hz₁ hz₂ hw₁ hd₁ hd₂) x
  have hlinear : ‖G * Real.exp x - G' * Real.exp x‖ = Real.exp x * |G - G'| := by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  unfold gaugeReconstructionVelocity
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  rw [hlinear, add_sub_add_comm]
  apply add_le_add le_rfl
  refine (norm_add_le_of_le h₁ h₂).trans_eq ?_
  unfold gaugeVelocityCorrectionBound
  rw [abs_of_nonneg hM]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Four actual reconstructed Cauchy data at the same cutoff have a finite
explicit common Lipschitz constant. The only fixed-point premises are the
already constructed normalized equations and their calculated contraction
bounds. Derivatives here are actual derivatives of the reconstructed profiles. -/
theorem reconstructed_cauchyData_parameter_difference_le {κ M X F G F' G' : ℝ}
    (α : Ioo (0 : ℝ) 2) (hφ : scalarContractionBound κ M X α ≤ 1 / 2)
    (hA : gaugeContractionBound M X α ≤ 1 / 2)
    {z w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M)
    (hzfix : z = (BoundedContinuousFunction.const (Iic X) F,
      BoundedContinuousFunction.const (Iic X) G) + nonlinearCorrection κ X α z)
    (hwfix : w = (BoundedContinuousFunction.const (Iic X) F',
      BoundedContinuousFunction.const (Iic X) G') + nonlinearCorrection κ X α w) :
    max
      (max |psiReconstruction κ α z F X - psiReconstruction κ α w F' X|
        |deriv (psiReconstruction κ α z F) X - deriv (psiReconstruction κ α w F') X|)
      (max |gaugeReconstruction α z G X - gaugeReconstruction α w G' X|
        |deriv (gaugeReconstruction α z G) X - deriv (gaugeReconstruction α w G') X|) ≤
      cauchyDataLipschitzBound κ M X α * max |F - F'| |G - G'| := by
  let D := max |F - F'| |G - G'|
  have hD : 0 ≤ D := (abs_nonneg (F - F')).trans (le_max_left _ _)
  have hnorm := normalized_fixedPoint_parameter_difference_le α hφ hA hz hw hzfix hwfix
  have hdF : |F - F'| ≤ D := le_max_left _ _
  have hdG : |G - G'| ≤ D := le_max_right _ _
  let t : Iic X := ⟨X, le_rfl⟩
  have hfst : ‖z.1 t - w.1 t‖ ≤ ‖z - w‖ :=
    ((z.1 - w.1).norm_coe_le_norm t).trans (norm_fst_le (z - w))
  have hsnd : ‖z.2 t - w.2 t‖ ≤ ‖z - w‖ :=
    ((z.2 - w.2).norm_coe_le_norm t).trans (norm_snd_le (z - w))
  have hψ : |psiReconstruction κ α z F X - psiReconstruction κ α w F' X| ≤
      (2 * Real.exp ((α : ℝ) * X)) * D := by
    rw [psiReconstruction, psiReconstruction, add_sub_add_left_eq_sub]
    rw [scalarReconstruction_eq_of_fixedPoint α hzfix t,
      scalarReconstruction_eq_of_fixedPoint α hwfix t, ← mul_sub, ← Real.norm_eq_abs,
      norm_mul, Real.norm_eq_abs (Real.exp ((α : ℝ) * X)),
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hfst.trans hnorm) (Real.exp_pos _).le).trans_eq (by ring)
  have hg : |gaugeReconstruction α z G X - gaugeReconstruction α w G' X| ≤
      (2 * Real.exp X) * D := by
    rw [gaugeReconstruction_eq_of_fixedPoint α hzfix t,
      gaugeReconstruction_eq_of_fixedPoint α hwfix t, ← mul_sub, ← Real.norm_eq_abs,
      norm_mul, Real.norm_eq_abs (Real.exp X), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hsnd.trans hnorm) (Real.exp_pos _).le).trans_eq (by ring)
  have hs0 := scalarVelocityCorrectionBound_nonneg κ M X α
  have hg0 := gaugeVelocityCorrectionBound_nonneg M X α
  have hsvel : |deriv (psiReconstruction κ α z F) X - deriv (psiReconstruction κ α w F') X| ≤
      (|(α : ℝ)| * Real.exp ((α : ℝ) * X) +
        2 * scalarVelocityCorrectionBound κ M X α) * D := by
    rw [(hasDerivAt_psiReconstruction κ α z F X).deriv,
      (hasDerivAt_psiReconstruction κ α w F' X).deriv, ← Real.norm_eq_abs]
    refine (scalarReconstructionVelocity_difference_le α hz hw X).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hdF (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_left hnorm hs0)).trans_eq ?_
    ring
  have hgvel : |deriv (gaugeReconstruction α z G) X - deriv (gaugeReconstruction α w G') X| ≤
      (Real.exp X + 2 * gaugeVelocityCorrectionBound M X α) * D := by
    rw [(hasDerivAt_gaugeReconstruction α z G X).deriv,
      (hasDerivAt_gaugeReconstruction α w G' X).deriv, ← Real.norm_eq_abs]
    refine (gaugeReconstructionVelocity_difference_le α hz hw X).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hdG (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hnorm hg0)).trans_eq ?_
    ring
  have hslinear : 0 ≤ |(α : ℝ)| * Real.exp ((α : ℝ) * X) :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hsc : |(α : ℝ)| * Real.exp ((α : ℝ) * X) +
      2 * scalarVelocityCorrectionBound κ M X α ≤ cauchyDataLipschitzBound κ M X α := by
    unfold cauchyDataLipschitzBound
    linarith only [Real.exp_pos ((α : ℝ) * X), Real.exp_pos X, hg0]
  have hgc : Real.exp X + 2 * gaugeVelocityCorrectionBound M X α ≤
      cauchyDataLipschitzBound κ M X α := by
    unfold cauchyDataLipschitzBound
    linarith only [Real.exp_pos ((α : ℝ) * X), Real.exp_pos X, hs0, hslinear]
  have hψc : 2 * Real.exp ((α : ℝ) * X) ≤ cauchyDataLipschitzBound κ M X α := by
    unfold cauchyDataLipschitzBound
    linarith only [Real.exp_pos X, hs0, hg0, hslinear]
  have hgc' : 2 * Real.exp X ≤ cauchyDataLipschitzBound κ M X α := by
    unfold cauchyDataLipschitzBound
    linarith only [Real.exp_pos ((α : ℝ) * X), Real.exp_pos X, hs0, hg0, hslinear]
  exact max_le
    (max_le (hψ.trans (mul_le_mul_of_nonneg_right hψc hD))
      (hsvel.trans (mul_le_mul_of_nonneg_right hsc hD)))
    (max_le (hg.trans (mul_le_mul_of_nonneg_right hgc' hD))
      (hgvel.trans (mul_le_mul_of_nonneg_right hgc hD)))

/-- A single negative cutoff produces a whole family of actual classical
left germs over the bounded coefficient box, with the explicit common Cauchy
data estimate. No fixed point, contraction estimate, or parameter-continuity
property is an outer premise. -/
theorem exists_negative_cutoff_lipschitz_leftGerms (κ M : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (hM : 0 < M) :
    ∃ X < (0 : ℝ),
      ∃ Ψ A : {p : ℝ × ℝ // max |p.1| |p.2| ≤ M / 2} → ℝ → ℝ,
        (∀ p, IsLeftGerm κ X α p.val.1 p.val.2 (Ψ p) (A p)) ∧
        ∀ p q,
          max (max |Ψ p X - Ψ q X| |deriv (Ψ p) X - deriv (Ψ q) X|)
            (max |A p X - A q X| |deriv (A p) X - deriv (A q) X|) ≤
          cauchyDataLipschitzBound κ M X α *
            max |p.val.1 - q.val.1| |p.val.2 - q.val.2| := by
  classical
  obtain ⟨X, hX, hφ, hA⟩ := exists_negative_contraction_cutoff κ M α
  let P := {p : ℝ × ℝ // max |p.1| |p.2| ≤ M / 2}
  have hex : ∀ p : P, ∃ z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ),
      ‖z‖ ≤ M ∧ z = (BoundedContinuousFunction.const (Iic X) p.val.1,
        BoundedContinuousFunction.const (Iic X) p.val.2) + nonlinearCorrection κ X α z := by
    intro p
    exact (exists_unique_normalized_fixedPoint α hM hφ.le hA.le p.val.1 p.val.2 p.property).exists
  choose Z hZ using hex
  refine ⟨X, hX, (fun p => psiReconstruction κ α (Z p) p.val.1),
    (fun p => gaugeReconstruction α (Z p) p.val.2), ?_, ?_⟩
  · intro p
    exact reconstruction_isLeftGerm α hα (hZ p).2
  · intro p q
    exact reconstructed_cauchyData_parameter_difference_le α hφ.le hA.le
      (hZ p).1 (hZ q).1 (hZ p).2 (hZ q).2

/-- The uniform family and parameter estimate in the original source range,
using the literal source rate `√2 κ`. -/
theorem exists_negative_cutoff_lipschitz_leftGerms_sourceRange (κ M : ℝ)
    (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) (hM : 0 < M) :
    ∃ X < (0 : ℝ),
      ∃ Ψ A : {p : ℝ × ℝ // max |p.1| |p.2| ≤ M / 2} → ℝ → ℝ,
        (∀ p, IsLeftGerm κ X (leftGermRate κ hκ hκ₂) p.val.1 p.val.2 (Ψ p) (A p)) ∧
        ∀ p q,
          max (max |Ψ p X - Ψ q X| |deriv (Ψ p) X - deriv (Ψ q) X|)
            (max |A p X - A q X| |deriv (A p) X - deriv (A q) X|) ≤
          cauchyDataLipschitzBound κ M X (leftGermRate κ hκ hκ₂) *
            max |p.val.1 - q.val.1| |p.val.2 - q.val.2| :=
  exists_negative_cutoff_lipschitz_leftGerms κ M (leftGermRate κ hκ hκ₂)
    (leftGermRate_sq κ hκ hκ₂) hM

end GiantVortex.CHMO

end
