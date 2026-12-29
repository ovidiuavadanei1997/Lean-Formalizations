module

public import GiantVortex.CHMOGaugePositivity
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The scalar range in CHMO Lemma 2.2

A supplied classical scalar profile with the original endpoint values stays
strictly between −1 and 1 when its gauge is positive. A violation of a weak
bound gives an interior maximum on a finite interval, with positive second
derivative. Equality at the upper bound has the same contradiction because
the gauge is strictly positive. Applying the upper bound also to the negated
profile gives the lower bound.

The final wrapper obtains gauge positivity from the original gauge equation
and boundary data. No solution or transition layer is constructed here.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex.CHMOScalarRange

/-- A continuous real function whose value exceeds both finite endpoint
limits has a local maximum at least as high as that value. The maximum is
obtained on a finite closed interval with strictly lower endpoint values. -/
theorem exists_localMax_of_two_finite_limits
    {f : ℝ → ℝ} {l r x₀ : ℝ} (hf : Continuous f)
    (hleft : Tendsto f atBot (𝓝 l)) (hright : Tendsto f atTop (𝓝 r))
    (hl : l < f x₀) (hr : r < f x₀) :
    ∃ c : ℝ, f x₀ ≤ f c ∧ IsLocalMax f c := by
  have hleft' : ∀ᶠ x in atBot, f x < f x₀ :=
    hleft.eventually (eventually_lt_nhds hl)
  obtain ⟨a, hfa, hax₀⟩ := (hleft'.and (eventually_lt_atBot x₀)).exists
  have hright' : ∀ᶠ x in atTop, f x < f x₀ :=
    hright.eventually (eventually_lt_nhds hr)
  obtain ⟨b, hfb, hx₀b⟩ := (hright'.and (eventually_gt_atTop x₀)).exists
  have hx₀I : x₀ ∈ Icc a b := ⟨hax₀.le, hx₀b.le⟩
  obtain ⟨c, hcI, hcm⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀I⟩ hf.continuousOn
  have hfc : f x₀ ≤ f c := hcm hx₀I
  have hac : a < c := by
    by_contra hn
    have hca : c = a := le_antisymm (le_of_not_gt hn) hcI.1
    rw [hca] at hfc
    exact hfa.not_ge hfc
  have hcb : c < b := by
    by_contra hn
    have hbc : c = b := le_antisymm hcI.2 (le_of_not_gt hn)
    rw [hbc] at hfc
    exact hfb.not_ge hfc
  exact ⟨c, hfc, hcm.isLocalMax (Icc_mem_nhds hac hcb)⟩

/-- The upper scalar barrier only needs that both finite endpoint values are
at most one. This also applies to the negative of the physical scalar profile.
Gauge positivity excludes contact with the barrier itself. -/
theorem scalar_lt_one
    (κ : ℝ) (Ψ A : ℝ → ℝ) (l r : ℝ) (hκ : 0 < κ)
    (hΨ : ContDiff ℝ 2 Ψ)
    (hode : ∀ x : ℝ, deriv (deriv Ψ) x =
      κ ^ 2 * Ψ x * ((Ψ x) ^ 2 - 1 + (A x) ^ 2))
    (hleft : Tendsto Ψ atBot (𝓝 l)) (hright : Tendsto Ψ atTop (𝓝 r))
    (hl : l ≤ 1) (hr : r ≤ 1) (hApos : ∀ x : ℝ, 0 < A x) :
    ∀ x : ℝ, Ψ x < 1 := by
  have hle : ∀ x : ℝ, Ψ x ≤ 1 := by
    intro x
    by_contra hn
    have hvalue : 1 < Ψ x := lt_of_not_ge hn
    obtain ⟨c, hxc, hmax⟩ := exists_localMax_of_two_finite_limits
      hΨ.continuous hleft hright (hl.trans_lt hvalue) (hr.trans_lt hvalue)
    have hcvalue : 1 < Ψ c := hvalue.trans_le hxc
    have hcpos : 0 < Ψ c := lt_trans (by norm_num) hcvalue
    have hbracket : 0 < (Ψ c) ^ 2 - 1 + (A c) ^ 2 := by
      nlinarith only [hcvalue, sq_nonneg (Ψ c - 1), sq_nonneg (A c)]
    have hsecondpos : 0 < deriv (deriv Ψ) c := by
      rw [hode c]
      exact mul_pos (mul_pos (sq_pos_of_pos hκ) hcpos) hbracket
    exact (not_lt_of_ge
      (CHMOGauge.second_deriv_nonpos_of_localMax hmax hΨ.continuous.continuousAt))
      hsecondpos
  intro x
  by_contra hn
  have hvalue : Ψ x = 1 := le_antisymm (hle x) (le_of_not_gt hn)
  have hmax : IsLocalMax Ψ x := by
    exact Filter.Eventually.of_forall (fun y => by simpa only [hvalue] using hle y)
  have hsecondpos : 0 < deriv (deriv Ψ) x := by
    rw [hode x, hvalue]
    simpa only [one_pow, mul_one, sub_self, zero_add] using
      mul_pos (sq_pos_of_pos hκ) (sq_pos_of_pos (hApos x))
  exact (not_lt_of_ge
    (CHMOGauge.second_deriv_nonpos_of_localMax hmax hΨ.continuous.continuousAt))
    hsecondpos

/-- The scalar range asserted in CHMO Lemma 2.2 for a supplied classical
profile and a positive gauge, with the original two scalar endpoint values. -/
theorem scalar_range
    (κ : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ) (hΨ : ContDiff ℝ 2 Ψ)
    (hode : ∀ x : ℝ, deriv (deriv Ψ) x =
      κ ^ 2 * Ψ x * ((Ψ x) ^ 2 - 1 + (A x) ^ 2))
    (hleft : Tendsto Ψ atBot (𝓝 1)) (hright : Tendsto Ψ atTop (𝓝 0))
    (hApos : ∀ x : ℝ, 0 < A x) :
    ∀ x : ℝ, -1 < Ψ x ∧ Ψ x < 1 := by
  have hupper := scalar_lt_one κ Ψ A 1 0 hκ hΨ hode hleft hright
    (by norm_num) (by norm_num) hApos
  have hnegode : ∀ x : ℝ, deriv (deriv (fun t => -Ψ t)) x =
      κ ^ 2 * (-Ψ x) * ((-Ψ x) ^ 2 - 1 + (A x) ^ 2) := by
    intro x
    simpa only [deriv.fun_neg', deriv.fun_neg, neg_sq, mul_neg, neg_mul] using
      congrArg Neg.neg (hode x)
  have hnegleft : Tendsto (fun t => -Ψ t) atBot (𝓝 (-1 : ℝ)) := hleft.neg
  have hnegright : Tendsto (fun t => -Ψ t) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using hright.neg
  have hlower := scalar_lt_one κ (fun t => -Ψ t) A (-1) 0 hκ hΨ.neg
    hnegode hnegleft hnegright (by norm_num) (by norm_num) hApos
  intro x
  exact ⟨by linarith only [hlower x], hupper x⟩

/-- The same range bound for an actual supplied CHMO pair. Strict gauge
positivity is proved from its equation and boundary data rather than assumed.
The limiting positive gauge slope is left as the source parameter `h`. -/
theorem scalar_range_of_chmo
    (κ h : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ) (hh : 0 < h)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * ((Ψ x) ^ 2 - 1 + (A x) ^ 2) ∧
      deriv (deriv A) x = (Ψ x) ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1))
    (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0))
    (hArightderiv : Tendsto (deriv A) atTop (𝓝 h)) :
    ∀ x : ℝ, -1 < Ψ x ∧ Ψ x < 1 := by
  have hgauge := CHMOGauge.gauge_positive κ h Ψ A hh hΨ hA hode hAleft hArightderiv
  exact scalar_range κ Ψ A hκ hΨ (fun x => (hode x).1) hΨleft hΨright
    (fun x => (hgauge x).1)

end GiantVortex.CHMOScalarRange

end
