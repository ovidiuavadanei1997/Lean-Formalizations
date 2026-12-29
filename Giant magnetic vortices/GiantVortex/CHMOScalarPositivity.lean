module

public import GiantVortex.CHMOEnergy
public import GiantVortex.CHMOScalarRange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict positivity of the CHMO scalar profile

For a supplied classical transition pair, the gauge signs and scalar range
have already been proved from the equations and boundary data. If the scalar
were negative, its finite limits would give a negative global minimum −r,
with 0 < r < 1. The last preceding crossing of +r and this minimum bound a
finite interval on which a modified scalar energy is nondecreasing. It has
positive derivative at an interior scalar zero, so its endpoint values are
strictly ordered, contradicting the literal energy formulas there.

This is a finite-interval proof supplement for the positivity conclusion of
CHMO Lemma 2.2. No first-zero escape theorem or existence assertion is assumed.
Strict positivity follows from nonnegativity and classical IVP uniqueness.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex.CHMOScalarPositivity

/-- The literal auxiliary energy used on an interval where |Ψ| ≤ r. -/
@[expose] noncomputable def tiltedScalarEnergy
    (κ r : ℝ) (Ψ A : ℝ → ℝ) (x : ℝ) : ℝ :=
  CHMOEnergy.scalarEnergy κ Ψ x - κ ^ 2 / 2 * A x ^ 2 * (Ψ x ^ 2 - r ^ 2)

/-- Its derivative is a positive gauge factor times the scalar range gap.
Only the actual scalar equation is used in this local calculation. -/
theorem hasDerivAt_tiltedScalarEnergy {κ r x : ℝ} {Ψ A : ℝ → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (hA : ContDiffAt ℝ 2 A x)
    (hode : deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2)) :
    HasDerivAt (tiltedScalarEnergy κ r Ψ A)
      (κ ^ 2 * A x * deriv A x * (r ^ 2 - Ψ x ^ 2)) x := by
  have hΨ₀ := (hΨ.differentiableAt (by norm_num)).hasDerivAt
  have hA₀ := (hA.differentiableAt (by norm_num)).hasDerivAt
  have hE := CHMOEnergy.hasDerivAt_scalarEnergy hΨ hode
  have hD := hE.sub
    (((hA₀.pow 2).const_mul (κ ^ 2 / 2)).mul ((hΨ₀.pow 2).sub_const (r ^ 2)))
  convert hD using 1
  · rfl
  · simp only [Pi.pow_apply]
    ring

private theorem strict_endpoint_order_of_monotone_deriv_pos
    {f : ℝ → ℝ} {a b c : ℝ} (hm : MonotoneOn f (Icc a b))
    (hc : c ∈ Ioo a b) (hderiv : 0 < deriv f c) : f a < f b := by
  have hab : a ≤ b := (hc.1.trans hc.2).le
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hc' : c ∈ Icc a b := ⟨hc.1.le, hc.2.le⟩
  by_contra hn
  have heq : f a = f b := le_antisymm (hm ha hb hab) (le_of_not_gt hn)
  have hfc : f c = f a := by
    have hlow := hm ha hc' hc.1.le
    have hhigh := hm hc' hb hc.2.le
    linarith only [heq, hlow, hhigh]
  have hconstant : f =ᶠ[𝓝 c] (fun _ => f c) := by
    filter_upwards [Icc_mem_nhds hc.1 hc.2] with y hy
    have hlow := hm ha hy hy.1
    have hhigh := hm hy hb hy.2
    linarith only [heq, hfc, hlow, hhigh]
  have hzero : deriv f c = 0 := by
    simpa only [deriv_const] using hconstant.deriv_eq
  exact hderiv.ne' hzero

private theorem last_crossing_before_negative_value
    {f : ℝ → ℝ} {r b : ℝ} (hf : Continuous f)
    (hleft : Tendsto f atBot (𝓝 1)) (hr : 0 < r) (hrone : r < 1)
    (hb : f b = -r) :
    ∃ a : ℝ, a < b ∧ f a = r ∧ ∀ x ∈ Ioo a b, f x < r := by
  have hleft' : ∀ᶠ x in atBot, r < f x :=
    hleft.eventually (eventually_gt_nhds hrone)
  obtain ⟨d, hdr, hdb⟩ := (hleft'.and (eventually_lt_atBot b)).exists
  obtain ⟨e, heI, her⟩ := intermediate_value_Icc' hdb.le hf.continuousOn
    (show r ∈ Icc (f b) (f d) by rw [hb]; exact ⟨by linarith only [hr], hdr.le⟩)
  let s : Set ℝ := Icc d b ∩ {x | f x = r}
  have hscompact : IsCompact s :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hsnonempty : s.Nonempty := ⟨e, heI, her⟩
  obtain ⟨a, ha, hgreatest⟩ := hscompact.exists_isGreatest hsnonempty
  have hfa : f a = r := ha.2
  have hab : a < b := by
    have hale : a ≤ b := ha.1.2
    apply lt_of_le_of_ne hale
    intro heq
    have habvalue : f a = -r := by rw [heq, hb]
    have hcontr : r = -r := hfa.symm.trans habvalue
    linarith only [hr, hcontr]
  refine ⟨a, hab, hfa, ?_⟩
  intro x hx
  by_contra hn
  obtain ⟨e, heI, her⟩ := intermediate_value_Icc' hx.2.le hf.continuousOn
    (show r ∈ Icc (f b) (f x) by
      rw [hb]
      exact ⟨by linarith only [hr], le_of_not_gt hn⟩)
  have heS : e ∈ s := ⟨⟨ha.1.1.trans (hx.1.le.trans heI.1), heI.2⟩, her⟩
  exact (hx.1.trans_le heI.1).not_ge (hgreatest heS)

/-- A classical scalar solution with the source limits is nonnegative once
the already proved lower range bound and strict gauge signs are supplied.
All minimum, crossing, and finite-interval energy steps are proved here. -/
theorem scalar_nonneg_of_gauge_signs
    (κ : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ, deriv (deriv Ψ) x =
      κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2))
    (hleft : Tendsto Ψ atBot (𝓝 1)) (hright : Tendsto Ψ atTop (𝓝 0))
    (hlower : ∀ x : ℝ, -1 < Ψ x)
    (hApos : ∀ x : ℝ, 0 < A x) (hAprime : ∀ x : ℝ, 0 < deriv A x) :
    ∀ x : ℝ, 0 ≤ Ψ x := by
  intro x₀
  by_contra hn
  have hnegative : Ψ x₀ < 0 := lt_of_not_ge hn
  have haway : ∀ᶠ x in cocompact ℝ, Ψ x₀ ≤ Ψ x := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    constructor
    · exact (hleft.eventually (eventually_gt_nhds
        (show Ψ x₀ < 1 by linarith only [hnegative]))).mono (fun _ hx => hx.le)
    · exact (hright.eventually (eventually_gt_nhds hnegative)).mono (fun _ hx => hx.le)
  obtain ⟨b, hbmin⟩ := hΨ.continuous.exists_forall_le' x₀ haway
  have hbnegative : Ψ b < 0 := (hbmin x₀).trans_lt hnegative
  let r : ℝ := -Ψ b
  have hr : 0 < r := neg_pos.mpr hbnegative
  have hrone : r < 1 := by dsimp only [r]; linarith only [hlower b]
  have hbr : Ψ b = -r := by simp only [r, neg_neg]
  obtain ⟨a, hab, har, hupper⟩ :=
    last_crossing_before_negative_value hΨ.continuous hleft hr hrone hbr
  have hbLocalMin : IsLocalMin Ψ b := Filter.Eventually.of_forall hbmin
  have hdb : deriv Ψ b = 0 := hbLocalMin.deriv_eq_zero
  let P : ℝ → ℝ := tiltedScalarEnergy κ r Ψ A
  have hD : ∀ x : ℝ, HasDerivAt P
      (κ ^ 2 * A x * deriv A x * (r ^ 2 - Ψ x ^ 2)) x := fun x =>
    hasDerivAt_tiltedScalarEnergy hΨ.contDiffAt hA.contDiffAt (hode x)
  have hdiff : Differentiable ℝ P := fun x => (hD x).differentiableAt
  have hgap : ∀ x ∈ Ioo a b, 0 ≤ r ^ 2 - Ψ x ^ 2 := by
    intro x hx
    have hlow : -r ≤ Ψ x := hbr ▸ hbmin x
    have hhigh : Ψ x ≤ r := (hupper x hx).le
    have hm := mul_nonneg (sub_nonneg.mpr hhigh)
      (show 0 ≤ r + Ψ x by linarith only [hlow])
    nlinarith only [hm]
  have hmono : MonotoneOn P (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hD x).deriv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg κ) (hApos x).le) (hAprime x).le)
      (hgap x hx)
  obtain ⟨c, hcI, hczero⟩ := intermediate_value_Ioo' hab.le hΨ.continuous.continuousOn
    (show (0 : ℝ) ∈ Ioo (Ψ b) (Ψ a) by rw [hbr, har]; exact ⟨by linarith only [hr], hr⟩)
  have hPderiv : 0 < deriv P c := by
    rw [(hD c).deriv, hczero]
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hκ) (hApos c)) (hAprime c))
        (sq_pos_of_pos hr)
  have hstrict : P a < P b := strict_endpoint_order_of_monotone_deriv_pos hmono hcI hPderiv
  have hendpoint : P b ≤ P a := by
    dsimp only [P, tiltedScalarEnergy, CHMOEnergy.scalarEnergy]
    rw [hbr, har, hdb]
    nlinarith only [sq_nonneg (deriv Ψ a)]
  exact hstrict.not_ge hendpoint

/-- Strict scalar positivity for an actual supplied classical CHMO
transition pair. The range and gauge signs follow from their proved helpers;
any zero of the resulting nonnegative profile is excluded by IVP uniqueness.
No transition-layer existence claim is included. -/
theorem scalar_positive_of_chmo
    (κ h : ℝ) (Ψ A : ℝ → ℝ) (hκ : 0 < κ) (hh : 0 < h)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ x : ℝ,
      deriv (deriv Ψ) x = κ ^ 2 * Ψ x * (Ψ x ^ 2 - 1 + A x ^ 2) ∧
      deriv (deriv A) x = Ψ x ^ 2 * A x)
    (hΨleft : Tendsto Ψ atBot (𝓝 1)) (hΨright : Tendsto Ψ atTop (𝓝 0))
    (hAleft : Tendsto A atBot (𝓝 0))
    (hAright : Tendsto (deriv A) atTop (𝓝 h)) : ∀ x : ℝ, 0 < Ψ x := by
  have hgauge := CHMOGauge.gauge_positive κ h Ψ A hh hΨ hA hode hAleft hAright
  have hrange := CHMOScalarRange.scalar_range κ Ψ A hκ hΨ (fun x => (hode x).1)
    hΨleft hΨright (fun x => (hgauge x).1)
  have hnonneg := scalar_nonneg_of_gauge_signs κ Ψ A hκ hΨ hA
    (fun x => (hode x).1) hΨleft hΨright (fun x => (hrange x).1)
    (fun x => (hgauge x).1) (fun x => (hgauge x).2.1)
  intro x
  by_contra hn
  have hzero : Ψ x = 0 := le_antisymm (le_of_not_gt hn) (hnonneg x)
  have hmin : IsLocalMin Ψ x := by
    exact Filter.Eventually.of_forall (fun y => by simpa only [hzero] using hnonneg y)
  have hallzero := CHMOIVP.scalar_eq_zero_of_double_zero κ Ψ A x hΨ hA hode
    hzero hmin.deriv_eq_zero
  have hzeroFun : Ψ = (fun _ : ℝ => (0 : ℝ)) := by
    funext t
    simpa only [Pi.zero_apply] using congrFun hallzero t
  have hconstant : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 (1 : ℝ)) := by
    rw [← hzeroFun]
    exact hΨleft
  have hcontr : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hconstant
  norm_num at hcontr

end GiantVortex.CHMOScalarPositivity

end
