module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact zeroth/first weighted exterior exponential moment. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex

theorem weighted_exponential_tail_integrable {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-c * (u - ρ))) (Ioi ρ) := by
  have hi : IntegrableOn (fun u : ℝ => u * Real.exp (-c * u)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) zero_lt_one hc
  have hh := (hi.mono_set (Ioi_subset_Ioi hρ)).mul_const (Real.exp (c * ρ))
  change IntegrableOn (fun u : ℝ => u * Real.exp (-c * u) * Real.exp (c * ρ)) (Ioi ρ) at hh
  apply hh.congr_fun _ measurableSet_Ioi
  intro u _
  dsimp only
  rw [show -c * (u - ρ) = -c * u + c * ρ by ring, Real.exp_add]
  ring

theorem weighted_exponential_tail_integral {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) :
    (∫ u : ℝ in Ioi ρ, u * Real.exp (-c * (u - ρ))) = ρ / c + 1 / c ^ 2 := by
  let F : ℝ → ℝ := fun u => -(u / c + 1 / c ^ 2) * Real.exp (-c * (u - ρ))
  have hd : ∀ u : ℝ, HasDerivAt F (u * Real.exp (-c * (u - ρ))) u := by
    intro u
    have hh := ((((hasDerivAt_id u).div_const c).add_const (1 / c ^ 2)).neg).mul
      ((((hasDerivAt_id u).sub_const ρ).const_mul (-c)).exp)
    simp only [id_eq, Pi.neg_apply] at hh
    convert hh using 1
    field_simp
    ring
  have ht0 : Tendsto (fun u : ℝ => Real.exp (-c * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have ht1 : Tendsto (fun u : ℝ => u * Real.exp (-c * u)) atTop (𝓝 0) := by
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
    simp only [pow_one, Function.comp_apply, id_eq, mul_zero] at hh
    convert hh using 1
    funext u
    simp only [neg_mul]
    field_simp
  have htF : Tendsto F atTop (𝓝 0) := by
    have hh := ((ht1.div_const c).add (ht0.div_const (c ^ 2))).neg.mul_const (Real.exp (c * ρ))
    simp only [zero_div, add_zero, neg_zero, zero_mul] at hh
    convert hh using 1
    funext u
    dsimp only [F]
    rw [show -c * (u - ρ) = -c * u + c * ρ by ring, Real.exp_add]
    ring
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u)
    (weighted_exponential_tail_integrable hc hρ) htF
  simpa only [F, sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] using hh

end GiantVortex
end
