module

public import GiantVortex.CHMOLeftGerm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The explicit zero-gauge comparison orbit

The scalar orbit with leading coefficient −1 and zero gauge crosses zero
with negative derivative. This is the comparison orbit in the small-gauge
shooting argument, not a positive CHMO boundary-value solution.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace GiantVortex.CHMO

/-- Literal scalar comparison profile with normalized left coefficient −1. -/
@[expose] noncomputable def zeroGaugeScalar (α x : ℝ) : ℝ :=
  (2 - Real.exp (α * x)) / (2 + Real.exp (α * x))

/-- Its explicit scalar velocity. -/
@[expose] noncomputable def zeroGaugeVelocity (α x : ℝ) : ℝ :=
  -4 * α * Real.exp (α * x) / (2 + Real.exp (α * x)) ^ 2

private theorem zeroGauge_denom_ne (α x : ℝ) : 2 + Real.exp (α * x) ≠ 0 := by
  have h := Real.exp_pos (α * x)
  linarith

theorem hasDerivAt_zeroGaugeScalar (α x : ℝ) :
    HasDerivAt (zeroGaugeScalar α) (zeroGaugeVelocity α x) x := by
  have he := ((hasDerivAt_id x).const_mul α).exp
  simp only [id_eq, mul_one] at he
  convert ((he.const_sub 2).div (he.const_add 2) (zeroGauge_denom_ne α x)) using 1
  · rfl
  · dsimp only [zeroGaugeVelocity]
    ring

theorem hasDerivAt_zeroGaugeVelocity (α x : ℝ) :
    HasDerivAt (zeroGaugeVelocity α)
      (4 * α ^ 2 * Real.exp (α * x) * (Real.exp (α * x) - 2) /
        (2 + Real.exp (α * x)) ^ 3) x := by
  have he := ((hasDerivAt_id x).const_mul α).exp
  simp only [id_eq, mul_one] at he
  have hd := (he.const_mul (-4 * α)).div ((he.const_add 2).pow 2)
    (pow_ne_zero 2 (zeroGauge_denom_ne α x))
  simp only [Pi.pow_apply] at hd
  convert hd using 1
  · rfl
  · field_simp [zeroGauge_denom_ne α x]
    ring

theorem contDiff_zeroGaugeScalar (α : ℝ) : ContDiff ℝ 2 (zeroGaugeScalar α) := by
  exact (contDiff_const.sub (by fun_prop)).div
    (contDiff_const.add (by fun_prop)) (zeroGauge_denom_ne α)

/-- The exact scalar equation for the comparison orbit. -/
theorem zeroGaugeScalar_ode {κ α : ℝ} (hα : α ^ 2 = 2 * κ ^ 2) (x : ℝ) :
    deriv (deriv (zeroGaugeScalar α)) x =
      κ ^ 2 * zeroGaugeScalar α x * (zeroGaugeScalar α x ^ 2 - 1) := by
  have hd : deriv (zeroGaugeScalar α) = zeroGaugeVelocity α :=
    funext fun t => (hasDerivAt_zeroGaugeScalar α t).deriv
  rw [hd, (hasDerivAt_zeroGaugeVelocity α x).deriv]
  unfold zeroGaugeScalar
  rw [hα]
  field_simp [zeroGauge_denom_ne α x]
  ring

private theorem zeroGauge_exp_left {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => Real.exp (α * x)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hα).2 tendsto_id)

theorem tendsto_zeroGaugeScalar_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (zeroGaugeScalar α) atBot (𝓝 1) := by
  have he := zeroGauge_exp_left hα
  have hc : Tendsto (fun _ : ℝ => (2 : ℝ)) atBot (𝓝 2) := tendsto_const_nhds
  convert (hc.sub he).div (hc.add he) (by norm_num : (2 : ℝ) + 0 ≠ 0) using 1
  · funext x
    simp only [zeroGaugeScalar, Pi.div_apply]
  · norm_num

theorem tendsto_zeroGaugeScalar_leading {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => (zeroGaugeScalar α x - 1) / Real.exp (α * x))
      atBot (𝓝 (-1)) := by
  have heq : (fun x : ℝ => (zeroGaugeScalar α x - 1) / Real.exp (α * x)) =
      fun x => -2 / (2 + Real.exp (α * x)) := by
    funext x
    unfold zeroGaugeScalar
    field_simp [zeroGauge_denom_ne α x, Real.exp_ne_zero (α * x)]
    ring
  rw [heq]
  have hc : Tendsto (fun _ : ℝ => (-2 : ℝ)) atBot (𝓝 (-2)) := tendsto_const_nhds
  have ht := hc.div (tendsto_const_nhds.add (zeroGauge_exp_left hα))
    (by norm_num : (2 : ℝ) + 0 ≠ 0)
  convert ht using 1
  norm_num

theorem tendsto_zeroGaugeScalar_derivative_leading {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => deriv (zeroGaugeScalar α) x / Real.exp (α * x))
      atBot (𝓝 (-α)) := by
  have heq : (fun x : ℝ => deriv (zeroGaugeScalar α) x / Real.exp (α * x)) =
      fun x => (-4 * α) / (2 + Real.exp (α * x)) ^ 2 := by
    funext x
    rw [(hasDerivAt_zeroGaugeScalar α x).deriv]
    unfold zeroGaugeVelocity
    field_simp [zeroGauge_denom_ne α x, Real.exp_ne_zero (α * x)]
  rw [heq]
  have hc : Tendsto (fun _ : ℝ => -4 * α) atBot (𝓝 (-4 * α)) := tendsto_const_nhds
  have ht := hc.div
    ((tendsto_const_nhds.add (zeroGauge_exp_left hα)).pow 2)
    (by norm_num : ((2 : ℝ) + 0) ^ 2 ≠ 0)
  convert ht using 1
  congr 1
  norm_num
  ring

/-- The zero-gauge orbit is an actual left germ at every cutoff. -/
theorem zeroGaugeScalar_isLeftGerm (κ X : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) :
    IsLeftGerm κ X α (-1) 0 (zeroGaugeScalar α) (fun _ => 0) := by
  refine {
    psi_regular := contDiff_zeroGaugeScalar α
    gauge_regular := contDiff_const
    equations := ?_
    psi_left := tendsto_zeroGaugeScalar_atBot α.property.1
    gauge_left := tendsto_const_nhds
    scalar_leading := tendsto_zeroGaugeScalar_leading α.property.1
    scalar_derivative_leading := ?_
    gauge_leading := ?_
    gauge_derivative_leading := ?_ }
  · intro x _
    constructor
    · simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using zeroGaugeScalar_ode hα x
    · simp only [deriv_const', deriv_const, mul_zero]
  · simpa only [mul_neg_one] using tendsto_zeroGaugeScalar_derivative_leading α.property.1
  · simpa only [zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0))
  · simpa only [deriv_const, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0))

/-- The comparison has a concrete finite scalar crossing with strictly
negative derivative for every positive rate. -/
theorem zeroGaugeScalar_crossing {α : ℝ} (hα : 0 < α) :
    zeroGaugeScalar α (Real.log 2 / α) = 0 ∧
      deriv (zeroGaugeScalar α) (Real.log 2 / α) = -α / 2 ∧
      deriv (zeroGaugeScalar α) (Real.log 2 / α) < 0 := by
  have he : Real.exp (α * (Real.log 2 / α)) = 2 := by
    rw [mul_div_cancel₀ _ (ne_of_gt hα), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hv : deriv (zeroGaugeScalar α) (Real.log 2 / α) = -α / 2 := by
    rw [(hasDerivAt_zeroGaugeScalar α _).deriv]
    unfold zeroGaugeVelocity
    rw [he]
    ring
  refine ⟨?_, hv, ?_⟩
  · simp only [zeroGaugeScalar, he, sub_self, zero_div]
  · rw [hv]
    linarith

end GiantVortex.CHMO

end
