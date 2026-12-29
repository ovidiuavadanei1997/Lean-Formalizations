module

public import GiantVortex.CHMONonlinear
public import GiantVortex.CHMOGreenODE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Actual classical CHMO solutions near negative infinity

The profiles below are explicit finite sums of the convergent Green responses.
A genuine normalized Volterra fixed point proves their nonlinear equations
on its original half-line. The fixed point is then produced by the checked
uniform-cutoff contraction theorem. No global continuation or shooting
conclusion is asserted here.
-/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

namespace GiantVortex.CHMO

/-- Literal unnormalized scalar correction reconstructed from bounded inputs. -/
@[expose] noncomputable def scalarReconstruction {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F x : ℝ) : ℝ :=
  F * Real.exp ((α : ℝ) * x) + κ ^ 2 *
    (greenResponse α.property.1 (by linarith [α.property.1] : (α : ℝ) < 2 * α)
        ((3 : ℝ) • z.1 ^ 2) x +
      greenResponse α.property.1 (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3) x +
      greenResponse α.property.1 α.property.2 (z.2 ^ 2) x +
      greenResponse α.property.1 (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2) x)

/-- Literal magnetic profile reconstructed from the two gauge responses. -/
@[expose] noncomputable def gaugeReconstruction {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G x : ℝ) : ℝ :=
  G * Real.exp x +
    (greenResponse (by norm_num : (0 : ℝ) < 1)
        (by linarith [α.property.1] : (1 : ℝ) < 1 + α) ((2 : ℝ) • (z.1 * z.2)) x +
      greenResponse (by norm_num : (0 : ℝ) < 1)
        (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α) (z.1 ^ 2 * z.2) x)

/-- The order parameter is one plus the literal scalar correction. -/
@[expose] noncomputable def psiReconstruction {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F x : ℝ) : ℝ :=
  1 + scalarReconstruction κ α z F x

/-- The scalar derivative is an explicit sum of the proved Green velocities. -/
@[expose] noncomputable def scalarReconstructionVelocity {X : ℝ} (κ : ℝ)
    (α : Ioo (0 : ℝ) 2) (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F x : ℝ) : ℝ :=
  ((α : ℝ) * F) * Real.exp ((α : ℝ) * x) + κ ^ 2 *
    (greenVelocity α.property.1 (by linarith [α.property.1] : (α : ℝ) < 2 * α)
        ((3 : ℝ) • z.1 ^ 2) x +
      greenVelocity α.property.1 (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3) x +
      greenVelocity α.property.1 α.property.2 (z.2 ^ 2) x +
      greenVelocity α.property.1 (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2) x)

/-- The magnetic derivative uses the corresponding two Green velocities. -/
@[expose] noncomputable def gaugeReconstructionVelocity {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G x : ℝ) : ℝ :=
  G * Real.exp x +
    (greenVelocity (by norm_num : (0 : ℝ) < 1)
        (by linarith [α.property.1] : (1 : ℝ) < 1 + α) ((2 : ℝ) • (z.1 * z.2)) x +
      greenVelocity (by norm_num : (0 : ℝ) < 1)
        (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α) (z.1 ^ 2 * z.2) x)

theorem hasDerivAt_scalarReconstruction {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F x : ℝ) :
    HasDerivAt (scalarReconstruction κ α z F) (scalarReconstructionVelocity κ α z F x) x := by
  have he := (((hasDerivAt_id x).const_mul (α : ℝ)).exp).const_mul F
  have h₁ := hasDerivAt_greenResponse α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2) x
  have h₂ := hasDerivAt_greenResponse α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3) x
  have h₃ := hasDerivAt_greenResponse α.property.1 α.property.2 (z.2 ^ 2) x
  have h₄ := hasDerivAt_greenResponse α.property.1
    (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2) x
  convert he.add ((((h₁.add h₂).add h₃).add h₄).const_mul (κ ^ 2)) using 1
  · funext y
    rfl
  · unfold scalarReconstructionVelocity
    simp only [id_eq, mul_one]
    ring

theorem hasDerivAt_gaugeReconstruction {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G x : ℝ) :
    HasDerivAt (gaugeReconstruction α z G) (gaugeReconstructionVelocity α z G x) x := by
  have h₁ := hasDerivAt_greenResponse (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + α) ((2 : ℝ) • (z.1 * z.2)) x
  have h₂ := hasDerivAt_greenResponse (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α) (z.1 ^ 2 * z.2) x
  exact ((Real.hasDerivAt_exp x).const_mul G).add (h₁.add h₂)

theorem hasDerivAt_psiReconstruction {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F x : ℝ) :
    HasDerivAt (psiReconstruction κ α z F) (scalarReconstructionVelocity κ α z F x) x :=
  (hasDerivAt_scalarReconstruction κ α z F x).const_add 1

theorem contDiff_two_scalarReconstruction {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F : ℝ) :
    ContDiff ℝ 2 (scalarReconstruction κ α z F) := by
  have h₁ := contDiff_two_greenResponse α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2)
  have h₂ := contDiff_two_greenResponse α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3)
  have h₃ := contDiff_two_greenResponse α.property.1 α.property.2 (z.2 ^ 2)
  have h₄ := contDiff_two_greenResponse α.property.1
    (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2)
  exact (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => F * Real.exp ((α : ℝ) * x))).add
    (contDiff_const.mul (((h₁.add h₂).add h₃).add h₄))

theorem contDiff_two_gaugeReconstruction {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G : ℝ) :
    ContDiff ℝ 2 (gaugeReconstruction α z G) := by
  exact (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => G * Real.exp x)).add
    ((contDiff_two_greenResponse (by norm_num : (0 : ℝ) < 1)
      (by linarith [α.property.1] : (1 : ℝ) < 1 + α) ((2 : ℝ) • (z.1 * z.2))).add
      (contDiff_two_greenResponse (by norm_num : (0 : ℝ) < 1)
        (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α) (z.1 ^ 2 * z.2)))

theorem contDiff_two_psiReconstruction {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F : ℝ) :
    ContDiff ℝ 2 (psiReconstruction κ α z F) :=
  contDiff_const.add (contDiff_two_scalarReconstruction κ α z F)

private theorem exp_pair (r x : ℝ) : Real.exp (-r * x) * Real.exp (r * x) = 1 := by
  rw [← Real.exp_add]
  have he : -r * x + r * x = 0 := by ring
  rw [he, Real.exp_zero]

private theorem exp_div (v r x : ℝ) : v / Real.exp (r * x) = Real.exp (-r * x) * v := by
  rw [neg_mul, Real.exp_neg]
  ring

/-- The genuine fixed point gives the reconstructed scalar value at every
point of its original half-line. -/
theorem scalarReconstruction_eq_of_fixedPoint {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    {z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)}
    (hfix : z = (BoundedContinuousFunction.const (Iic X) F,
      BoundedContinuousFunction.const (Iic X) G) + nonlinearCorrection κ X α z)
    (x : Iic X) :
    scalarReconstruction κ α z F (x : ℝ) = Real.exp ((α : ℝ) * (x : ℝ)) * z.1 x := by
  have heq := congrArg (fun w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ) => w.1 x) hfix
  change z.1 x = F + κ ^ 2 * (_ + _ + _ + _) at heq
  simp only [weightedGreen_eq_normalized_greenResponse] at heq
  have hnorm : Real.exp (-(α : ℝ) * (x : ℝ)) * scalarReconstruction κ α z F (x : ℝ) = z.1 x := by
    rw [heq]
    unfold scalarReconstruction
    have hp := exp_pair (α : ℝ) (x : ℝ)
    linear_combination F * hp
  calc
    scalarReconstruction κ α z F (x : ℝ) = Real.exp ((α : ℝ) * (x : ℝ)) *
        (Real.exp (-(α : ℝ) * (x : ℝ)) * scalarReconstruction κ α z F (x : ℝ)) := by
      rw [← mul_assoc, mul_comm (Real.exp ((α : ℝ) * (x : ℝ))), exp_pair, one_mul]
    _ = _ := congrArg (fun v => Real.exp ((α : ℝ) * (x : ℝ)) * v) hnorm

/-- The magnetic reconstruction similarly agrees with the actual normalized
fixed-point input. -/
theorem gaugeReconstruction_eq_of_fixedPoint {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    {z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)}
    (hfix : z = (BoundedContinuousFunction.const (Iic X) F,
      BoundedContinuousFunction.const (Iic X) G) + nonlinearCorrection κ X α z)
    (x : Iic X) :
    gaugeReconstruction α z G (x : ℝ) = Real.exp (x : ℝ) * z.2 x := by
  have heq := congrArg (fun w : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ) => w.2 x) hfix
  change z.2 x = G + (_ + _) at heq
  simp only [weightedGreen_eq_normalized_greenResponse, neg_one_mul] at heq
  have hnorm : Real.exp (-(x : ℝ)) * gaugeReconstruction α z G (x : ℝ) = z.2 x := by
    rw [heq]
    unfold gaugeReconstruction
    have hp : Real.exp (-(x : ℝ)) * Real.exp (x : ℝ) = 1 := by
      simpa only [one_mul, neg_one_mul] using exp_pair 1 (x : ℝ)
    linear_combination G * hp
  calc
    gaugeReconstruction α z G (x : ℝ) = Real.exp (x : ℝ) *
        (Real.exp (-(x : ℝ)) * gaugeReconstruction α z G (x : ℝ)) := by
      have hp : Real.exp (x : ℝ) * Real.exp (-(x : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← mul_assoc, hp, one_mul]
    _ = _ := congrArg (fun v => Real.exp (x : ℝ) * v) hnorm

/-- Differentiating the explicit scalar velocity gives its linear operator
and the four actual extended forcings. -/
theorem hasDerivAt_scalarReconstructionVelocity {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F x : ℝ) :
    HasDerivAt (scalarReconstructionVelocity κ α z F)
      ((α : ℝ) ^ 2 * scalarReconstruction κ α z F x + κ ^ 2 *
        (greenForcing (2 * α) X ((3 : ℝ) • z.1 ^ 2) x +
          greenForcing (3 * α) X (z.1 ^ 3) x + greenForcing 2 X (z.2 ^ 2) x +
          greenForcing (2 + α) X (z.1 * z.2 ^ 2) x)) x := by
  have he := (((hasDerivAt_id x).const_mul (α : ℝ)).exp).const_mul ((α : ℝ) * F)
  have h₁ := hasDerivAt_greenVelocity α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2) x
  have h₂ := hasDerivAt_greenVelocity α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3) x
  have h₃ := hasDerivAt_greenVelocity α.property.1 α.property.2 (z.2 ^ 2) x
  have h₄ := hasDerivAt_greenVelocity α.property.1
    (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2) x
  convert he.add ((((h₁.add h₂).add h₃).add h₄).const_mul (κ ^ 2)) using 1
  · funext y
    rfl
  · unfold scalarReconstruction
    simp only [id_eq, mul_one]
    ring

/-- The gauge velocity obeys the corresponding literal forced equation. -/
theorem hasDerivAt_gaugeReconstructionVelocity {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G x : ℝ) :
    HasDerivAt (gaugeReconstructionVelocity α z G)
      (gaugeReconstruction α z G x +
        (greenForcing (1 + α) X ((2 : ℝ) • (z.1 * z.2)) x +
          greenForcing (1 + 2 * α) X (z.1 ^ 2 * z.2) x)) x := by
  have h₁ := hasDerivAt_greenVelocity (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + α) ((2 : ℝ) • (z.1 * z.2)) x
  have h₂ := hasDerivAt_greenVelocity (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α) (z.1 ^ 2 * z.2) x
  convert ((Real.hasDerivAt_exp x).const_mul G).add (h₁.add h₂) using 1
  · funext y
    rfl
  · unfold gaugeReconstruction
    ring

private theorem exp_double (r x : ℝ) : Real.exp ((2 * r) * x) = Real.exp (r * x) ^ 2 := by
  rw [show (2 * r) * x = r * x + r * x by ring, Real.exp_add, pow_two]

private theorem exp_triple (r x : ℝ) : Real.exp ((3 * r) * x) = Real.exp (r * x) ^ 3 := by
  rw [show (3 * r) * x = r * x + (r * x + r * x) by ring, Real.exp_add, Real.exp_add]
  ring

/-- The scalar nonlinear CHMO equation holds on the actual fixed-point
half-line; no equation beyond that half-line is claimed. -/
theorem psiReconstruction_ode_of_fixedPoint {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2)
    {z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)}
    (hfix : z = (BoundedContinuousFunction.const (Iic X) F,
      BoundedContinuousFunction.const (Iic X) G) + nonlinearCorrection κ X α z)
    (x : Iic X) :
    deriv (deriv (psiReconstruction κ α z F)) (x : ℝ) =
      κ ^ 2 * psiReconstruction κ α z F (x : ℝ) *
        (psiReconstruction κ α z F (x : ℝ) ^ 2 - 1 + gaugeReconstruction α z G (x : ℝ) ^ 2) := by
  have hd : deriv (psiReconstruction κ α z F) = scalarReconstructionVelocity κ α z F :=
    funext fun t => (hasDerivAt_psiReconstruction κ α z F t).deriv
  rw [hd, (hasDerivAt_scalarReconstructionVelocity κ α z F (x : ℝ)).deriv]
  simp only [greenForcing_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.pow_apply, BoundedContinuousFunction.mul_apply, smul_eq_mul]
  unfold psiReconstruction
  rw [scalarReconstruction_eq_of_fixedPoint α hfix x, gaugeReconstruction_eq_of_fixedPoint α hfix x,
    hα, exp_double, exp_triple]
  have he₂ : Real.exp (2 * (x : ℝ)) = Real.exp (x : ℝ) ^ 2 := by
    simpa only [mul_one, one_mul] using exp_double 1 (x : ℝ)
  rw [he₂, add_mul, Real.exp_add, he₂]
  ring

/-- The magnetic nonlinear CHMO equation follows on that same half-line. -/
theorem gaugeReconstruction_ode_of_fixedPoint {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    {z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)}
    (hfix : z = (BoundedContinuousFunction.const (Iic X) F,
      BoundedContinuousFunction.const (Iic X) G) + nonlinearCorrection κ X α z)
    (x : Iic X) :
    deriv (deriv (gaugeReconstruction α z G)) (x : ℝ) =
      psiReconstruction κ α z F (x : ℝ) ^ 2 * gaugeReconstruction α z G (x : ℝ) := by
  have hd : deriv (gaugeReconstruction α z G) = gaugeReconstructionVelocity α z G :=
    funext fun t => (hasDerivAt_gaugeReconstruction α z G t).deriv
  rw [hd, (hasDerivAt_gaugeReconstructionVelocity α z G (x : ℝ)).deriv]
  simp only [greenForcing_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.pow_apply, BoundedContinuousFunction.mul_apply, smul_eq_mul]
  unfold psiReconstruction
  rw [scalarReconstruction_eq_of_fixedPoint α hfix x, gaugeReconstruction_eq_of_fixedPoint α hfix x]
  simp only [add_mul, Real.exp_add, one_mul, exp_double]
  ring

/-- The scalar leading coefficient follows from the actual rate-gap limits. -/
theorem tendsto_normalized_scalarReconstruction {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F : ℝ) :
    Tendsto (fun x => scalarReconstruction κ α z F x / Real.exp ((α : ℝ) * x))
      atBot (𝓝 F) := by
  have h₁ := tendsto_normalized_greenResponse_atBot α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2)
  have h₂ := tendsto_normalized_greenResponse_atBot α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3)
  have h₃ := tendsto_normalized_greenResponse_atBot α.property.1 α.property.2 (z.2 ^ 2)
  have h₄ := tendsto_normalized_greenResponse_atBot α.property.1
    (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2)
  have ht := (((((h₁.add h₂).add h₃).add h₄).const_mul (κ ^ 2))).const_add F
  simp only [add_zero, mul_zero] at ht
  convert ht using 1
  funext x
  rw [exp_div]
  unfold scalarReconstruction
  linear_combination F * exp_pair (α : ℝ) x

/-- The differentiated scalar leading coefficient is proved independently
from the companion velocity bounds, rather than assumed. -/
theorem tendsto_normalized_scalarReconstructionVelocity {X : ℝ} (κ : ℝ)
    (α : Ioo (0 : ℝ) 2) (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F : ℝ) :
    Tendsto (fun x => scalarReconstructionVelocity κ α z F x / Real.exp ((α : ℝ) * x))
      atBot (𝓝 ((α : ℝ) * F)) := by
  have h₁ := tendsto_normalized_greenVelocity_atBot α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 2 * α) ((3 : ℝ) • z.1 ^ 2)
  have h₂ := tendsto_normalized_greenVelocity_atBot α.property.1
    (by linarith [α.property.1] : (α : ℝ) < 3 * α) (z.1 ^ 3)
  have h₃ := tendsto_normalized_greenVelocity_atBot α.property.1 α.property.2 (z.2 ^ 2)
  have h₄ := tendsto_normalized_greenVelocity_atBot α.property.1
    (by linarith : (α : ℝ) < 2 + α) (z.1 * z.2 ^ 2)
  have ht := (((((h₁.add h₂).add h₃).add h₄).const_mul (κ ^ 2))).const_add ((α : ℝ) * F)
  simp only [add_zero, mul_zero] at ht
  convert ht using 1
  funext x
  rw [exp_div]
  unfold scalarReconstructionVelocity
  linear_combination ((α : ℝ) * F) * exp_pair (α : ℝ) x

theorem tendsto_normalized_scalarReconstruction_deriv {X : ℝ} (κ : ℝ)
    (α : Ioo (0 : ℝ) 2) (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F : ℝ) :
    Tendsto (fun x => deriv (scalarReconstruction κ α z F) x / Real.exp ((α : ℝ) * x))
      atBot (𝓝 ((α : ℝ) * F)) := by
  simp_rw [(hasDerivAt_scalarReconstruction κ α z F _).deriv]
  exact tendsto_normalized_scalarReconstructionVelocity κ α z F

theorem tendsto_normalized_psiReconstruction_deriv {X : ℝ} (κ : ℝ)
    (α : Ioo (0 : ℝ) 2) (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F : ℝ) :
    Tendsto (fun x => deriv (psiReconstruction κ α z F) x / Real.exp ((α : ℝ) * x))
      atBot (𝓝 ((α : ℝ) * F)) := by
  simp_rw [(hasDerivAt_psiReconstruction κ α z F _).deriv]
  exact tendsto_normalized_scalarReconstructionVelocity κ α z F

/-- The actual magnetic response has the prescribed leading coefficient. -/
theorem tendsto_normalized_gaugeReconstruction {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G : ℝ) :
    Tendsto (fun x => gaugeReconstruction α z G x / Real.exp x) atBot (𝓝 G) := by
  have h₁ := tendsto_normalized_greenResponse_atBot (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + α) ((2 : ℝ) • (z.1 * z.2))
  have h₂ := tendsto_normalized_greenResponse_atBot (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α) (z.1 ^ 2 * z.2)
  have ht := (h₁.add h₂).const_add G
  simp only [neg_one_mul, add_zero] at ht
  convert ht using 1
  funext x
  have he : gaugeReconstruction α z G x / Real.exp x =
      Real.exp (-x) * gaugeReconstruction α z G x := by
    simpa only [one_mul, neg_one_mul] using exp_div (gaugeReconstruction α z G x) 1 x
  rw [he]
  unfold gaugeReconstruction
  have hp : Real.exp (-x) * Real.exp x = 1 := by
    simpa only [one_mul, neg_one_mul] using exp_pair 1 x
  linear_combination G * hp

/-- The differentiated magnetic coefficient uses the proved velocity limit. -/
theorem tendsto_normalized_gaugeReconstruction_deriv {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G : ℝ) :
    Tendsto (fun x => deriv (gaugeReconstruction α z G) x / Real.exp x) atBot (𝓝 G) := by
  have h₁ := tendsto_normalized_greenVelocity_atBot (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + α) ((2 : ℝ) • (z.1 * z.2))
  have h₂ := tendsto_normalized_greenVelocity_atBot (by norm_num : (0 : ℝ) < 1)
    (by linarith [α.property.1] : (1 : ℝ) < 1 + 2 * α) (z.1 ^ 2 * z.2)
  have ht := (h₁.add h₂).const_add G
  simp only [neg_one_mul, add_zero] at ht
  simp_rw [(hasDerivAt_gaugeReconstruction α z G _).deriv]
  convert ht using 1
  funext x
  have he : gaugeReconstructionVelocity α z G x / Real.exp x =
      Real.exp (-x) * gaugeReconstructionVelocity α z G x := by
    simpa only [one_mul, neg_one_mul] using exp_div (gaugeReconstructionVelocity α z G x) 1 x
  rw [he]
  unfold gaugeReconstructionVelocity
  have hp : Real.exp (-x) * Real.exp x = 1 := by
    simpa only [one_mul, neg_one_mul] using exp_pair 1 x
  linear_combination G * hp

private theorem tendsto_zero_of_exp_normalized {f : ℝ → ℝ} {r L : ℝ}
    (hr : 0 < r) (hf : Tendsto (fun x => f x / Real.exp (r * x)) atBot (𝓝 L)) :
    Tendsto f atBot (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (r * x)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos hr).2 tendsto_id)
  have ht := he.mul hf
  simp only [zero_mul] at ht
  convert ht using 1
  funext x
  exact (mul_div_cancel₀ (f x) (Real.exp_ne_zero (r * x))).symm

theorem tendsto_psiReconstruction_atBot {X : ℝ} (κ : ℝ) (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (F : ℝ) :
    Tendsto (psiReconstruction κ α z F) atBot (𝓝 1) := by
  have ht := (tendsto_zero_of_exp_normalized α.property.1
    (tendsto_normalized_scalarReconstruction κ α z F)).const_add 1
  change Tendsto (fun x => 1 + scalarReconstruction κ α z F x) atBot (𝓝 1)
  simpa only [add_zero] using ht

theorem tendsto_gaugeReconstruction_atBot {X : ℝ} (α : Ioo (0 : ℝ) 2)
    (z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)) (G : ℝ) :
    Tendsto (gaugeReconstruction α z G) atBot (𝓝 0) := by
  apply tendsto_zero_of_exp_normalized (r := 1) (by norm_num)
  simpa only [one_mul] using tendsto_normalized_gaugeReconstruction α z G

/-- Exact local classical-solution and leading-coefficient properties. This
predicate includes no continuation, shooting, or uniqueness assertion. -/
structure IsLeftGerm (κ X : ℝ) (α : Ioo (0 : ℝ) 2) (F G : ℝ) (Ψ A : ℝ → ℝ) : Prop where
  psi_regular : ContDiff ℝ 2 Ψ
  gauge_regular : ContDiff ℝ 2 A
  equations : ∀ x ≤ X,
    deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x
  psi_left : Tendsto Ψ atBot (𝓝 1)
  gauge_left : Tendsto A atBot (𝓝 0)
  scalar_leading : Tendsto (fun x => (Ψ x - 1) / Real.exp ((α : ℝ) * x)) atBot (𝓝 F)
  scalar_derivative_leading :
    Tendsto (fun x => deriv Ψ x / Real.exp ((α : ℝ) * x)) atBot (𝓝 ((α : ℝ) * F))
  gauge_leading : Tendsto (fun x => A x / Real.exp x) atBot (𝓝 G)
  gauge_derivative_leading : Tendsto (fun x => deriv A x / Real.exp x) atBot (𝓝 G)

/-- Reconstruction for a supplied genuine fixed point, before the actual
existence theorem supplies such a point. -/
theorem reconstruction_isLeftGerm {κ X F G : ℝ} (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2)
    {z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ)}
    (hfix : z = (BoundedContinuousFunction.const (Iic X) F,
      BoundedContinuousFunction.const (Iic X) G) + nonlinearCorrection κ X α z) :
    IsLeftGerm κ X α F G (psiReconstruction κ α z F) (gaugeReconstruction α z G) := by
  refine {
    psi_regular := contDiff_two_psiReconstruction κ α z F
    gauge_regular := contDiff_two_gaugeReconstruction α z G
    equations := ?_
    psi_left := tendsto_psiReconstruction_atBot κ α z F
    gauge_left := tendsto_gaugeReconstruction_atBot α z G
    scalar_leading := ?_
    scalar_derivative_leading := tendsto_normalized_psiReconstruction_deriv κ α z F
    gauge_leading := tendsto_normalized_gaugeReconstruction α z G
    gauge_derivative_leading := tendsto_normalized_gaugeReconstruction_deriv α z G }
  · intro x hx
    exact ⟨psiReconstruction_ode_of_fixedPoint α hα hfix ⟨x, hx⟩,
      gaugeReconstruction_ode_of_fixedPoint α hfix ⟨x, hx⟩⟩
  · simpa only [psiReconstruction, add_sub_cancel_left] using
      tendsto_normalized_scalarReconstruction κ α z F

/-- A single negative cutoff works for every coefficient pair in the given
bounded box. Fixed points and regularity are produced, not assumed. -/
theorem exists_negative_cutoff_leftGerms (κ M : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (hM : 0 < M) :
    ∃ X < (0 : ℝ), ∀ F G : ℝ, max |F| |G| ≤ M / 2 →
      ∃ Ψ A : ℝ → ℝ, IsLeftGerm κ X α F G Ψ A := by
  obtain ⟨X, hX, hex⟩ := exists_negative_cutoff_fixedPoints κ M α hM
  refine ⟨X, hX, ?_⟩
  intro F G hFG
  obtain ⟨z, hz, _⟩ := hex F G hFG
  exact ⟨psiReconstruction κ α z F, gaugeReconstruction α z G,
    reconstruction_isLeftGerm α hα hz.2⟩

/-- The actual source rate belongs to the required interval throughout the
source range `0<κ<√2`. Its value is the literal `√2 κ`. -/
@[expose] noncomputable def leftGermRate (κ : ℝ) (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) :
    Ioo (0 : ℝ) 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨Real.sqrt 2 * κ, mul_pos hs hκ, ?_⟩
  have hm := mul_lt_mul_of_pos_left hκ₂ hs
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem leftGermRate_sq (κ : ℝ) (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) :
    (leftGermRate κ hκ hκ₂ : ℝ) ^ 2 = 2 * κ ^ 2 := by
  change (Real.sqrt 2 * κ) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Local classical CHMO germs exist in the actual source parameter range,
uniformly over every bounded box of the two leading coefficients. -/
theorem exists_negative_cutoff_leftGerms_sourceRange (κ M : ℝ)
    (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) (hM : 0 < M) :
    ∃ X < (0 : ℝ), ∀ F G : ℝ, max |F| |G| ≤ M / 2 →
      ∃ Ψ A : ℝ → ℝ, IsLeftGerm κ X (leftGermRate κ hκ hκ₂) F G Ψ A :=
  exists_negative_cutoff_leftGerms κ M (leftGermRate κ hκ hκ₂)
    (leftGermRate_sq κ hκ hκ₂) hM

end GiantVortex.CHMO

end
