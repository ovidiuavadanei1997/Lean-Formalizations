module

public import GiantVortex.Frozen.InterfaceSolutionV1
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverse conversion of arbitrary interface profiles

The affine boundary condition in the literal interface problem gives the CHMO
derivative endpoint because the gauge equation makes the transformed profile
eventually convex. No sign or derivative endpoint is assumed of the supplied
interface competitor.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex

/-- Fixed-width convex secants recover the slope of a finite affine
asymptote. Eventual nonnegative curvature is sufficient. -/
theorem tendsto_deriv_of_affine_of_eventually_nonneg_second
    (f : ℝ → ℝ) (m c : ℝ) (hf : ContDiff ℝ 2 f)
    (ha : Tendsto (fun x : ℝ => f x - (m * x + c)) atTop (𝓝 0))
    (hsecond : ∀ᶠ x : ℝ in atTop, 0 ≤ deriv (deriv f) x) :
    Tendsto (deriv f) atTop (𝓝 m) := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp hsecond
  have hd := hf.differentiable (by norm_num)
  have hconv : ConvexOn ℝ (Ici B) f :=
    convexOn_of_deriv2_nonneg (convex_Ici B) hf.continuous.continuousOn
      hd.differentiableOn hf.differentiable_deriv_two.differentiableOn
      (fun x hx => hB x (interior_subset hx))
  have hminus : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ)
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hplus : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hlower : Tendsto (fun x : ℝ => f x - f (x - 1)) atTop (𝓝 m) := by
    have heq : (fun x : ℝ => f x - f (x - 1)) =
        (fun x : ℝ => (f x - (m * x + c)) -
          (f (x - 1) - (m * (x - 1) + c)) + m) := by
      funext x
      ring
    rw [heq]
    simpa only [Function.comp_def, sub_self, zero_add] using
      (ha.sub (ha.comp hminus)).add_const m
  have hupper : Tendsto (fun x : ℝ => f (x + 1) - f x) atTop (𝓝 m) := by
    have heq : (fun x : ℝ => f (x + 1) - f x) =
        (fun x : ℝ => (f (x + 1) - (m * (x + 1) + c)) -
          (f x - (m * x + c)) + m) := by
      funext x
      ring
    rw [heq]
    simpa only [Function.comp_def, sub_self, zero_add] using
      ((ha.comp hplus).sub ha).add_const m
  apply hlower.squeeze' hupper
  · filter_upwards [eventually_ge_atTop (B + 1)] with x hx
    have hxB : B ≤ x := by linarith only [hx]
    have hxmB : B ≤ x - 1 := by linarith only [hx]
    have h := hconv.slope_le_deriv hxmB hxB (by linarith) (hd x)
    simpa only [slope_def_field, show x - (x - 1) = 1 by ring, div_one] using h
  · filter_upwards [eventually_ge_atTop (B + 1)] with x hx
    have hxB : B ≤ x := by linarith only [hx]
    have hxpB : B ≤ x + 1 := by linarith only [hx]
    have h := hconv.deriv_le_slope hxB hxpB (by linarith) (hd x)
    simpa only [slope_def_field, show x + 1 - x = 1 by ring, div_one] using h

private theorem deriv_neg_div (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (r s x : ℝ) :
    deriv (fun y => f (-y / r) / s) x =
      (deriv f (-x / r) * (-1 / r)) / s := by
  have h := (((hf (-x / r)).hasDerivAt.comp x
    ((hasDerivAt_id x).neg.div_const r)).div_const s).deriv
  simpa only [Function.comp_def, Pi.neg_apply, id_eq] using h

private theorem second_deriv_neg_div (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (r s x : ℝ) :
    deriv (deriv (fun y => f (-y / r) / s)) x =
      ((-1 / r) ^ 2 / s) * deriv (deriv f) (-x / r) := by
  have hfirst : deriv (fun y => f (-y / r) / s) =
      (fun y => (deriv f (-y / r) * (-1 / r)) / s) :=
    funext (fun y => deriv_neg_div f (hf.differentiable (by norm_num)) r s y)
  rw [hfirst]
  have h := ((((hf.differentiable_deriv_two (-x / r)).hasDerivAt.comp x
    ((hasDerivAt_id x).neg.div_const r)).mul_const (-1 / r)).div_const s).deriv
  calc
    deriv (fun y => (deriv f (-y / r) * (-1 / r)) / s) x =
        ((deriv (deriv f) (-x / r) * (-1 / r)) * (-1 / r)) / s := by
      simpa only [Function.comp_def, Pi.neg_apply, id_eq] using h
    _ = ((-1 / r) ^ 2 / s) * deriv (deriv f) (-x / r) := by ring

/-- Every supplied literal interface solution converts to an actual classical
CHMO pair with both the normalized affine and derivative endpoints. The latter
is proved using eventual convexity, without a positivity premise on the
interface competitor. This theorem asserts neither existence nor uniqueness. -/
theorem chmo_of_interfaceSolution
    (β : Set.Ioo (0 : ℝ) 4) (U : (ℝ → ℝ) × (ℝ → ℝ))
    (hU : InterfaceSolution β U) :
    let Ψ : ℝ → ℝ := fun X => U.1 (-X / Real.sqrt 2)
    let A : ℝ → ℝ := fun X => U.2 (-X / Real.sqrt 2) / Real.sqrt (β : ℝ)
    ContDiff ℝ 2 Ψ ∧ ContDiff ℝ 2 A ∧
      (∀ X, deriv (deriv Ψ) X =
        (β : ℝ) / 2 * Ψ X * (Ψ X ^ 2 - 1 + A X ^ 2)) ∧
      (∀ X, deriv (deriv A) X = Ψ X ^ 2 * A X) ∧
      Tendsto Ψ atBot (𝓝 1) ∧ Tendsto A atBot (𝓝 0) ∧
      Tendsto Ψ atTop (𝓝 0) ∧
      Tendsto (fun X : ℝ => A X - X / Real.sqrt 2) atTop (𝓝 0) ∧
      Tendsto (deriv A) atTop (𝓝 (1 / Real.sqrt 2)) := by
  rcases hU with ⟨hΦ, hΓ, hΦode, hΓode, hΦleft, hΓaffine, hΦright, hΓright⟩
  dsimp only
  let Ψ : ℝ → ℝ := fun X => U.1 (-X / Real.sqrt 2)
  let A : ℝ → ℝ := fun X => U.2 (-X / Real.sqrt 2) / Real.sqrt (β : ℝ)
  have hs₂ : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsβ : Real.sqrt (β : ℝ) ^ 2 = (β : ℝ) := Real.sq_sqrt β.property.1.le
  have hs₂pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsβpos : 0 < Real.sqrt (β : ℝ) := Real.sqrt_pos.mpr β.property.1
  have hfactor : (-1 / Real.sqrt (2 : ℝ)) ^ 2 = 1 / 2 := by
    simp only [div_pow, neg_sq, one_pow, hs₂]
  have hbot : Tendsto (fun X : ℝ => -X / Real.sqrt 2) atBot atTop :=
    tendsto_neg_atBot_atTop.atTop_div_const hs₂pos
  have htop : Tendsto (fun X : ℝ => -X / Real.sqrt 2) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const hs₂pos
  have hscale : ContDiff ℝ 2 (fun X : ℝ => -X / Real.sqrt 2) :=
    contDiff_id.neg.div_const _
  have hΨ : ContDiff ℝ 2 Ψ := hΦ.comp hscale
  have hA : ContDiff ℝ 2 A := (hΓ.comp hscale).div_const _
  have hΨode : ∀ X, deriv (deriv Ψ) X =
      (β : ℝ) / 2 * Ψ X * (Ψ X ^ 2 - 1 + A X ^ 2) := by
    intro X
    have hsecond : deriv (deriv Ψ) X =
        (1 / 2) * deriv (deriv U.1) (-X / Real.sqrt 2) := by
      simpa only [div_one, hfactor] using second_deriv_neg_div U.1 hΦ (Real.sqrt 2) 1 X
    rw [hsecond, hΦode]
    dsimp only [Ψ, A]
    rw [div_pow, hsβ]
    field_simp [ne_of_gt β.property.1]
    ring
  have hAode : ∀ X, deriv (deriv A) X = Ψ X ^ 2 * A X := by
    intro X
    rw [second_deriv_neg_div U.2 hΓ, hfactor, hΓode]
    dsimp only [Ψ, A]
    ring
  have hAaffine : Tendsto (fun X : ℝ => A X - X / Real.sqrt 2) atTop (𝓝 0) := by
    have heq : (fun X : ℝ => A X - X / Real.sqrt 2) =
        (fun X : ℝ => (U.2 (-X / Real.sqrt 2) +
          Real.sqrt (β : ℝ) * (-X / Real.sqrt 2)) / Real.sqrt (β : ℝ)) := by
      funext X
      dsimp only [A]
      field_simp [ne_of_gt hsβpos]
      ring
    rw [heq]
    simpa only [Function.comp_def, zero_div] using
      (hΓaffine.comp htop).div_const (Real.sqrt (β : ℝ))
  have hmaffine : Tendsto
      (fun X : ℝ => A X - ((1 / Real.sqrt 2) * X + 0)) atTop (𝓝 0) := by
    simpa only [one_div, mul_comm, div_eq_mul_inv, add_zero, one_mul] using hAaffine
  have hAevent : ∀ᶠ X : ℝ in atTop, 0 < A X := by
    have hrem : ∀ᶠ X : ℝ in atTop, -1 < A X - ((1 / Real.sqrt 2) * X + 0) :=
      hmaffine.eventually (eventually_gt_nhds (by norm_num))
    have hlin : Tendsto (fun X : ℝ => (1 / Real.sqrt 2) * X) atTop atTop :=
      tendsto_id.const_mul_atTop (one_div_pos.mpr hs₂pos)
    filter_upwards [hrem, hlin.eventually_gt_atTop 1] with X hr hl
    linarith only [hr, hl]
  have hAcurv : ∀ᶠ X : ℝ in atTop, 0 ≤ deriv (deriv A) X := by
    filter_upwards [hAevent] with X hAX
    rw [hAode]
    exact mul_nonneg (sq_nonneg (Ψ X)) hAX.le
  have hAprime := tendsto_deriv_of_affine_of_eventually_nonneg_second
    A (1 / Real.sqrt 2) 0 hA hmaffine hAcurv
  refine ⟨hΨ, hA, hΨode, hAode, hΦright.comp hbot, ?_, hΦleft.comp htop,
    hAaffine, hAprime⟩
  simpa only [Function.comp_def, zero_div] using
    (hΓright.comp hbot).div_const (Real.sqrt (β : ℝ))

end GiantVortex

end
