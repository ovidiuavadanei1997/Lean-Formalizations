module

public import GiantVortex.InterfaceJacobiMatrix
public import GiantVortex.InterfaceJacobiCoefficients
public import GiantVortex.TailDerivativeDecay
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Raw closed-ray state decay from the actual uniform coefficient producer.
Only closed-ray continuity, the interior literal state ODE and two position
limits are supplied. Regularity, curvature/velocity limits and whole closed
tail bounds are conclusions; no global extension is a premise. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.InterfaceJacobiClosedRayDecay

open InterfaceJacobiCoefficients

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)

/-- Genuine local regularity and the exact original position/velocity
identities follow from the actual first-order matrix on the open ray.
No ordinary derivative or value before the supplied cutoff is used. -/
theorem classical_on_Ioi (β : P) (S : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Ici S))
    (hdf : ∀ y : ℝ, S < y → HasDerivAt f (InterfaceJacobiMatrix.field β y (f y)) y) :
    ContDiffOn ℝ 1 f (Ioi S) ∧
    ContDiffOn ℝ 2 (fun y => f y 0) (Ioi S) ∧
    ContDiffOn ℝ 2 (fun y => f y 1) (Ioi S) ∧
    (∀ y : ℝ, S < y →
      deriv (fun t => f t 0) y = f y 2 ∧ deriv (fun t => f t 1) y = f y 3) ∧
    (∀ y : ℝ, S < y →
      deriv (deriv (fun t => f t 0)) y =
        (2 * (β : ℝ) + q11 β y) * f y 0 + q12 β y * f y 1 ∧
      deriv (deriv (fun t => f t 1)) y =
        q21 β y * f y 0 + (2 + q22 β y) * f y 1) := by
  have hfield : ContinuousOn (fun y => InterfaceJacobiMatrix.field β y (f y)) (Ioi S) :=
    (InterfaceJacobiMatrix.continuous_field β).continuousOn.clm_apply
      (hf.mono Ioi_subset_Ici_self)
  have hC1 : ContDiffOn ℝ 1 f (Ioi S) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => (hdf y hy).differentiableAt.differentiableWithinAt, by norm_num, ?_⟩
    exact contDiffOn_zero.mpr (hfield.congr (fun y hy => (hdf y hy).deriv))
  have hcoord (y : ℝ) (hy : S < y) (i : Fin 4) :
      HasDerivAt (fun t => f t i) (InterfaceJacobiMatrix.field β y (f y) i) y :=
    hasDerivAt_pi.mp (hdf y hy) i
  have htop0 (y : ℝ) (hy : S < y) : deriv (fun t => f t 0) y = f y 2 := by
    have h := hcoord y hy 0
    rw [InterfaceJacobiMatrix.field_apply] at h
    exact h.deriv
  have htop1 (y : ℝ) (hy : S < y) : deriv (fun t => f t 1) y = f y 3 := by
    have h := hcoord y hy 1
    rw [InterfaceJacobiMatrix.field_apply] at h
    exact h.deriv
  have hpos0 : ContDiffOn ℝ 2 (fun y => f y 0) (Ioi S) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨(contDiffOn_pi.mp hC1 0).differentiableOn (by norm_num), by norm_num, ?_⟩
    exact (contDiffOn_pi.mp hC1 2).congr (fun y hy => htop0 y hy)
  have hpos1 : ContDiffOn ℝ 2 (fun y => f y 1) (Ioi S) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨(contDiffOn_pi.mp hC1 1).differentiableOn (by norm_num), by norm_num, ?_⟩
    exact (contDiffOn_pi.mp hC1 3).congr (fun y hy => htop1 y hy)
  refine ⟨hC1, hpos0, hpos1, fun y hy => ⟨htop0 y hy, htop1 y hy⟩, ?_⟩
  intro y hy
  have hnear0 : deriv (fun t => f t 0) =ᶠ[𝓝 y] (fun t => f t 2) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact htop0 t ht
  have hnear1 : deriv (fun t => f t 1) =ᶠ[𝓝 y] (fun t => f t 3) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact htop1 t ht
  constructor
  · rw [hnear0.deriv_eq]
    have h := hcoord y hy 2
    rw [InterfaceJacobiMatrix.field_apply] at h
    change HasDerivAt (fun t => f t 2)
      (((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) *
        f y 0 + 2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * f y 1) y at h
    calc
      _ = _ := h.deriv
      _ = (2 * (β : ℝ) + q11 β y) * f y 0 + q12 β y * f y 1 := by
        unfold q11 q12
        ring
  · rw [hnear1.deriv_eq]
    have h := hcoord y hy 3
    rw [InterfaceJacobiMatrix.field_apply] at h
    change HasDerivAt (fun t => f t 3)
      (4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * f y 0 +
        2 * (interfaceOrbit β).1 y ^ 2 * f y 1) y at h
    calc
      _ = _ := h.deriv
      _ = q21 β y * f y 0 + (2 + q22 β y) * f y 1 := by
        unfold q21 q22
        ring

private theorem four_components_le_eight (a b c d e f g h : ℝ) :
    |a| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| ∧
    |b| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| ∧
    |c| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| ∧
    |d| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  have he := abs_nonneg e
  have hf := abs_nonneg f
  have hg := abs_nonneg g
  have hh := abs_nonneg h
  exact ⟨by linarith only [hb, hc, hd, he, hf, hg, hh],
    by linarith only [ha, hc, hd, he, hf, hg, hh],
    by linarith only [ha, hb, hd, he, hf, hg, hh],
    by linarith only [ha, hb, hc, he, hf, hg, hh]⟩

private theorem coefficient_limits_from_uniform_tail
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J) :
    Tendsto (q11 β) atTop (𝓝 0) ∧ Tendsto (q12 β) atTop (𝓝 0) ∧
    Tendsto (q21 β) atTop (𝓝 0) ∧ Tendsto (q22 β) atTop (𝓝 0) := by
  obtain ⟨gamma, M, hgamma, _, htail⟩ := exists_uniform_right_tail_bound J hJ
  have hmajor : Tendsto (fun y : ℝ => M * Real.exp (-gamma * y)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hgamma))).const_mul M
  have hlim (q : ℝ → ℝ)
      (hb : ∀ y : ℝ, 1 ≤ y → |q y| ≤ M * Real.exp (-gamma * y)) :
      Tendsto q atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      simpa only [Real.norm_eq_abs] using hb y hy
    · exact hmajor
  have hparts (y : ℝ) := four_components_le_eight
    (q11 β y) (q12 β y) (q21 β y) (q22 β y)
    (deriv (q11 β) y) (deriv (q12 β) y) (deriv (q21 β) y) (deriv (q22 β) y)
  exact ⟨hlim _ (fun y hy => (hparts y).1.trans (htail β hβ y hy)),
    hlim _ (fun y hy => (hparts y).2.1.trans (htail β hβ y hy)),
    hlim _ (fun y hy => (hparts y).2.2.1.trans (htail β hβ y hy)),
    hlim _ (fun y hy => (hparts y).2.2.2.trans (htail β hβ y hy))⟩

/-- Both velocity limits are produced from the two raw position limits.
The actual uniform q-tail producer is consumed; pointwise canonical
endpoint limits are not substituted for that dependency. -/
theorem velocity_limits_of_value_limits
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (S : ℝ) (f : ℝ → E) (hf : ContinuousOn f (Ici S))
    (hdf : ∀ y : ℝ, S < y → HasDerivAt f (InterfaceJacobiMatrix.field β y (f y)) y)
    (h0 : Tendsto (fun y => f y 0) atTop (𝓝 0))
    (h1 : Tendsto (fun y => f y 1) atTop (𝓝 0)) :
    Tendsto (fun y => f y 2) atTop (𝓝 0) ∧
      Tendsto (fun y => f y 3) atTop (𝓝 0) := by
  obtain ⟨_, hc0, hc1, htop, hacc⟩ := classical_on_Ioi β S f hf hdf
  obtain ⟨hq11, hq12, hq21, hq22⟩ := coefficient_limits_from_uniform_tail J hJ β hβ
  have hsecond0 : Tendsto (deriv (deriv (fun y => f y 0))) atTop (𝓝 0) := by
    have hR : Tendsto (fun y => (2 * (β : ℝ) + q11 β y) * f y 0 + q12 β y * f y 1)
        atTop (𝓝 0) := by
      convert ((hq11.const_add (2 * (β : ℝ))).mul h0).add (hq12.mul h1) using 1; norm_num
    apply (tendsto_congr' ?_).mpr hR
    filter_upwards [eventually_gt_atTop S] with y hy
    exact (hacc y hy).1
  have hsecond1 : Tendsto (deriv (deriv (fun y => f y 1))) atTop (𝓝 0) := by
    have hR : Tendsto (fun y => q21 β y * f y 0 + (2 + q22 β y) * f y 1)
        atTop (𝓝 0) := by
      convert (hq21.mul h0).add ((hq22.const_add 2).mul h1) using 1; norm_num
    apply (tendsto_congr' ?_).mpr hR
    filter_upwards [eventually_gt_atTop S] with y hy
    exact (hacc y hy).2
  have hd0 := Calculus.tendsto_deriv_zero_of_tendsto_of_second_deriv_zero_on_Ioi
    (fun y => f y 0) 0 S hc0 h0 hsecond0
  have hd1 := Calculus.tendsto_deriv_zero_of_tendsto_of_second_deriv_zero_on_Ioi
    (fun y => f y 1) 0 S hc1 h1 hsecond1
  constructor
  · apply (tendsto_congr' ?_).mpr hd0
    filter_upwards [eventually_gt_atTop S] with y hy
    exact (htop y hy).1.symm
  · apply (tendsto_congr' ?_).mpr hd1
    filter_upwards [eventually_gt_atTop S] with y hy
    exact (htop y hy).2.symm

theorem state_limit_of_value_limits
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (S : ℝ) (f : ℝ → E) (hf : ContinuousOn f (Ici S))
    (hdf : ∀ y : ℝ, S < y → HasDerivAt f (InterfaceJacobiMatrix.field β y (f y)) y)
    (h0 : Tendsto (fun y => f y 0) atTop (𝓝 0))
    (h1 : Tendsto (fun y => f y 1) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 (0 : E)) := by
  obtain ⟨h2, h3⟩ := velocity_limits_of_value_limits J hJ β hβ S f hf hdf h0 h1
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The original entire closed tail, including its cutoff, has a produced
strictly positive bound. Arbitrary off-ray behavior is unconstrained. -/
theorem state_bounded_on_Ici_of_value_limits
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (S : ℝ) (f : ℝ → E) (hf : ContinuousOn f (Ici S))
    (hdf : ∀ y : ℝ, S < y → HasDerivAt f (InterfaceJacobiMatrix.field β y (f y)) y)
    (h0 : Tendsto (fun y => f y 0) atTop (𝓝 0))
    (h1 : Tendsto (fun y => f y 1) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, S ≤ y → ‖f y‖ ≤ M := by
  have hlim := state_limit_of_value_limits J hJ β hβ S f hf hdf h0 h1
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim) 1 (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc S (max S A))).exists_bound_of_continuousOn
    (hf.mono (fun y hy => hy.1))
  refine ⟨max C 1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _), ?_⟩
  intro y hyS
  by_cases hy : y ≤ max S A
  · exact (hC y ⟨hyS, hy⟩).trans (le_max_left _ _)
  · have hyA : A ≤ y := (le_max_right S A).trans (not_le.mp hy).le
    have hb : ‖f y‖ ≤ 1 := by simpa only [dist_zero_right] using (hA y hyA).le
    exact hb.trans (le_max_right _ _)

end GiantVortex.InterfaceJacobiClosedRayDecay

end
