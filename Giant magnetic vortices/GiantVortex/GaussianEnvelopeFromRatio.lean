module

public import GiantVortex.MovingPowerGaussianAbsorption
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! A finite sharp Gaussian ratio controls polynomially larger jets at any
strictly weaker rate. Compact intervals retain arbitrary finite amplitudes. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.GaussianPolynomialAbsorption

theorem eventually_quadratic_abs_bound_of_ratio {u : ℝ → ℝ} {κ c ν A : ℝ}
    (hgap : c < κ)
    (hr : Tendsto (fun x => u x/(x^ν*Real.exp (-κ*x^2))) atTop (𝓝 A)) :
    ∀ᶠ x : ℝ in atTop, (1+x)^2*|u x| ≤ Real.exp (-c*x^2) := by
  have habs : ∀ᶠ x : ℝ in atTop,
      |u x/(x^ν*Real.exp (-κ*x^2))| ≤ |A|+1 := by
    have ht := hr.abs.eventually_lt_const (show |A| < |A|+1 by linarith)
    exact ht.mono (fun _ h => h.le)
  have hsmall := eventually_rpow_gaussian_absorption (4*(|A|+1)) (ν+2) hgap
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (1:ℝ),habs,hsmall] with x hx hab hs
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hm : 0 < x^ν*Real.exp (-κ*x^2) := mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _)
  rw [abs_div,abs_of_pos hm] at hab
  have hu : |u x| ≤ (|A|+1)*(x^ν*Real.exp (-κ*x^2)) := (div_le_iff₀ hm).mp hab
  have hp : (1+x)^2 ≤ 4*x^2 := by nlinarith only [hx,sq_nonneg (x-1)]
  calc
    (1+x)^2*|u x| ≤ 4*x^2*((|A|+1)*(x^ν*Real.exp (-κ*x^2))) :=
      mul_le_mul hp hu (abs_nonneg _) (by positivity)
    _ = (4*(|A|+1))*x^(ν+2)*Real.exp (-κ*x^2) := by
      rw [Real.rpow_add hx0,Real.rpow_two]
      ring
    _ ≤ Real.exp (-c*x^2) := by simpa only [Real.rpow_two] using hs

theorem exists_gaussian_bound_of_eventually {K c B : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici K))
    (htail : ∀ᶠ x : ℝ in atTop, |f x| ≤ B*Real.exp (-c*x^2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Ici K, |f x| ≤ A*Real.exp (-c*x^2) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp htail
  have hcont : ContinuousOn (fun x => f x*Real.exp (c*x^2)) (Icc K (max K T)) :=
    (hf.mono Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).continuousOn
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc K (max K T))).exists_bound_of_continuousOn hcont
  let A := max 1 (max B M)
  have hBA : B ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hMA : M ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  by_cases hTx : T ≤ x
  · exact (hT x hTx).trans (mul_le_mul_of_nonneg_right hBA (Real.exp_pos _).le)
  · have hb := (hM x ⟨hx,(lt_of_not_ge hTx).le.trans (le_max_right _ _)⟩).trans hMA
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] at hb
    have he : Real.exp (c*x^2)*Real.exp (-c*x^2) = 1 := by
      rw [← Real.exp_add,show c*x^2 + -c*x^2 = 0 by ring,Real.exp_zero]
    have hh := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-c*x^2)).le
    simpa only [mul_assoc,he,mul_one] using hh

end GiantVortex.GaussianPolynomialAbsorption
end
