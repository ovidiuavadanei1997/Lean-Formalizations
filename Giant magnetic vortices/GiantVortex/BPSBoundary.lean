module

public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.SpecialFunctions.Exp
import GiantVortex.InterfaceJacobiDecay
import GiantVortex.LeftJacobiRelativeJetBound
import GiantVortex.PlanarEnergyBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Boundary terms in the BPS square completion. Lemma 3.6 controls the
left velocity including the case of zero asymptotic coefficient. -/
public section
open Set Filter
open scoped Topology
namespace GiantVortex.BPS

private theorem weighted_recessive {x : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun y : ℝ => x y / Real.exp (-(y ^ 2) / 2)) atBot (𝓝 a)) :
    Tendsto (fun y => (1 + y ^ 2) * |x y|) atBot (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound 2
    (A := 1) (c := 1/2) (d := 1/4) one_pos (by norm_num)
  have he : Tendsto (fun y : ℝ => (1 + y ^ 2) * Real.exp (-(y ^ 2) / 2)) atBot (𝓝 0) := by
    refine squeeze_zero (fun y => by positivity) (fun y => ?_)
      (PlanarEnergyBoundary.gaussian_atBot_zero (by norm_num : (0 : ℝ) < 1/4) B)
    convert hB y using 1
    rw [Real.sq_sqrt (by positivity)]
    ring_nf
  have hp := he.mul h.abs
  rw [zero_mul] at hp
  apply hp.congr (fun y => ?_)
  rw [abs_div, abs_of_pos (Real.exp_pos _), mul_assoc,
    mul_div_cancel₀ _ (Real.exp_ne_zero _)]

private theorem left_velocity {β : Ioo (0 : ℝ) 4} (hβ : (β : ℝ) = 1)
    {V : (ℝ → ℝ) × (ℝ → ℝ)} (hV : InterfaceJacobiSolution β V)
    {a : ℝ} (h : Tendsto (fun y : ℝ => V.1 y / Real.exp (-(y ^ 2) / 2)) atBot (𝓝 a))
    (hz : Tendsto V.2 atBot (𝓝 0)) (hv : Tendsto (deriv V.2) atBot (𝓝 0)) :
    Tendsto (deriv V.1) atBot (𝓝 0) := by
  obtain ⟨K, B, _, hB, hbound⟩ :=
    NonlinearLeft.exists_uniform_left_jacobi_relative_bound {β} isCompact_singleton
  have ht := (weighted_recessive h).const_mul (2 * B)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_le_atBot (-K)] with y hy
  have he := hbound (-y) (by linarith) β (mem_singleton β) V hV
    ⟨a, by simpa only [hβ, Real.sqrt_one, sub_self, zero_div, Real.rpow_zero,
      neg_one_mul, one_mul] using h⟩ hz hv
  rw [neg_neg] at he
  rw [Real.norm_eq_abs]
  have hpoly : B * (1 + -y)^2 * |V.1 y| ≤ 2 * B * ((1 + y ^ 2) * |V.1 y|) := by
    rw [← mul_assoc (2 * B)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith only [mul_nonneg hB.le (sq_nonneg (1 + y))]
  linarith only [he, hpoly, abs_nonneg (V.1 y), abs_nonneg (V.2 y), abs_nonneg (deriv V.2 y)]

theorem boundary_limits (β : Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1)
    (V : (ℝ → ℝ) × (ℝ → ℝ)) (hV : InterfaceJacobiSolution β V)
    (hleft : ∃ a : ℝ, Tendsto (fun y : ℝ => V.1 y / Real.exp (-(y ^ 2) / 2)) atBot (𝓝 a))
    (hn : Tendsto V.2 atBot (𝓝 0) ∧ Tendsto (deriv V.2) atBot (𝓝 0))
    (hr : Tendsto V.1 atTop (𝓝 0) ∧ Tendsto V.2 atTop (𝓝 0)) :
    let B := fun y => (interfaceOrbit β).2 y * V.1 y ^ 2 +
      2 * (interfaceOrbit β).1 y * V.1 y * V.2 y -
      V.1 y * deriv V.1 y - (1 / 2 : ℝ) * (V.2 y * deriv V.2 y)
    Tendsto B atBot (𝓝 0) ∧ Tendsto B atTop (𝓝 0) := by
  intro B
  obtain ⟨_, _, _, _, hf, hg, hf', hg'⟩ := PlanarEnergyLocal.canonical_solution β
  constructor
  · obtain ⟨a, ha⟩ := hleft
    have hw := weighted_recessive ha
    have hx : Tendsto V.1 atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun y => ?_) hw
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by simp [sq_nonneg])
    have hy : Tendsto (fun y => y * V.1 y) atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun y => ?_) hw
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]) (abs_nonneg _)
    have hu := left_velocity hβ hV ha hn.1 hn.2
    have hgx : Tendsto (fun y => (interfaceOrbit β).2 y * V.1 y ^ 2) atBot (𝓝 0) := by
      have hh := ((hg.mul hx).sub (hy.const_mul (Real.sqrt (β : ℝ)))).mul hx
      simp only [mul_zero] at hh
      exact hh.congr fun y => by ring
    simpa only [B, mul_zero, zero_mul, add_zero, sub_zero] using
      (((hgx.add (((hf.const_mul 2).mul hx).mul hn.1)).sub (hx.mul hu)).sub
        ((hn.1.mul hn.2).const_mul (1/2 : ℝ)))
  · obtain ⟨hu, hv⟩ := InterfaceJacobiDecay.derivative_limits hV hr.1 hr.2
    simpa only [B, mul_zero, zero_mul, add_zero, sub_zero] using
      ((((hg'.mul (hr.1.pow 2)).add (((hf'.const_mul 2).mul hr.1).mul hr.2)).sub
        (hr.1.mul hu)).sub ((hr.2.mul hv).const_mul (1/2 : ℝ)))

end GiantVortex.BPS
end
