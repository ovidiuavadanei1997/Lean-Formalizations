module

public import GiantVortex.CHMOIVP
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gauge positivity for actual global CHMO solutions

The gauge signs in CHMO Lemma 2.2 are deduced from the differential equations
and boundary data. The nonnegativity argument uses a strict quadratic barrier
on a compact interval; strict positivity then follows from Cauchy uniqueness
under reflection of the gauge component. Convexity and a positive left secant
give the strict derivative sign. No existence of a transition layer is asserted.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex.CHMOGauge

/-- The second derivative at a continuous local maximum is nonpositive. -/
theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hp : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm, hmin] with y hy hy'
    exact le_antisymm hy hy'
  have hz : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  exact hp.ne' hz

/-- The second derivative at a continuous local minimum is nonnegative. -/
theorem second_deriv_nonneg_of_localMin {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMin f x) (hc : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  have h := second_deriv_nonpos_of_localMax hm.neg hc.neg
  simpa only [deriv.fun_neg', deriv.fun_neg, neg_nonpos] using h

private theorem tendsto_atTop_of_deriv_limit_pos {f : ℝ → ℝ} {h : ℝ}
    (hf : Differentiable ℝ f) (hh : 0 < h)
    (hlim : Tendsto (deriv f) atTop (𝓝 h)) : Tendsto f atTop atTop := by
  have hh₂ : 0 < h / 2 := half_pos hh
  have hevent : ∀ᶠ x in atTop, h / 2 < deriv f x :=
    hlim.eventually (eventually_gt_nhds (by linarith only [hh]))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hevent
  have hgrowth : ∀ x : ℝ, B ≤ x → h / 2 * (x - B) ≤ f x - f B := by
    intro x hx
    exact (convex_Ici B).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
      hf.differentiableOn (fun y hy => (hB y (interior_subset hy)).le)
      B (by exact le_rfl) x hx hx
  have hshift : Tendsto (fun x : ℝ => x - B) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-B) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hlinear : Tendsto (fun x : ℝ => f B + h / 2 * (x - B)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (f B) (hshift.const_mul_atTop hh₂)
  apply tendsto_atTop_mono' atTop ?_ hlinear
  filter_upwards [eventually_ge_atTop B] with x hx
  linarith only [hgrowth x hx]

private theorem nonneg_of_left_zero_right_infty {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hleft : Tendsto f atBot (𝓝 0)) (hright : Tendsto f atTop atTop)
    (hsecond : ∀ x : ℝ, f x < 0 → deriv (deriv f) x ≤ 0) :
    ∀ x : ℝ, 0 ≤ f x := by
  intro x₀
  by_contra hn
  have hneg : f x₀ < 0 := lt_of_not_ge hn
  have hhalf : f x₀ / 2 < 0 := by linarith only [hneg]
  have hleft' : ∀ᶠ x in atBot, f x₀ / 2 < f x :=
    hleft.eventually (eventually_gt_nhds hhalf)
  obtain ⟨a, ha, hax₀⟩ := (hleft'.and (eventually_lt_atBot x₀)).exists
  obtain ⟨b, hb, hx₀b⟩ :=
    ((hright.eventually_gt_atTop (f x₀ / 2)).and (eventually_gt_atTop x₀)).exists
  obtain ⟨ε, hε, hεsmall⟩ := exists_pos_mul_lt
    (show 0 < f x₀ / 2 - f x₀ by linarith only [hneg]) ((x₀ - a) * (b - x₀))
  let g : ℝ → ℝ := fun x => f x + ε * ((x - a) * (b - x))
  have hgx₀ : g x₀ < f x₀ / 2 := by
    dsimp only [g]
    nlinarith only [hεsmall]
  have hga : g a = f a := by simp only [g, sub_self, zero_mul, mul_zero, add_zero]
  have hgb : g b = f b := by simp only [g, sub_self, mul_zero, add_zero]
  have hgc : Continuous g := hf.continuous.add
    (continuous_const.mul ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)))
  have hx₀I : x₀ ∈ Icc a b := ⟨hax₀.le, hx₀b.le⟩
  obtain ⟨c, hcI, hcm⟩ := isCompact_Icc.exists_isMinOn ⟨x₀, hx₀I⟩ hgc.continuousOn
  have hgcmin : g c ≤ g x₀ := hcm hx₀I
  have hca : a < c := by
    by_contra h
    have heq : c = a := le_antisymm (le_of_not_gt h) hcI.1
    rw [heq, hga] at hgcmin
    linarith only [hgcmin, ha, hgx₀]
  have hcb : c < b := by
    by_contra h
    have heq : c = b := le_antisymm hcI.2 (le_of_not_gt h)
    rw [heq, hgb] at hgcmin
    linarith only [hgcmin, hb, hgx₀]
  have hfcneg : f c < 0 := by
    have hbarrier : 0 ≤ ε * ((c - a) * (b - c)) := mul_nonneg hε.le
      (mul_nonneg (sub_nonneg.mpr hcI.1) (sub_nonneg.mpr hcI.2))
    have hgneg : g c < 0 := hgcmin.trans_lt (hgx₀.trans hhalf)
    dsimp only [g] at hgneg
    linarith only [hgneg, hbarrier]
  have hgderiv : deriv g = fun x => deriv f x + ε * (a + b - 2 * x) := by
    funext x
    have hD := ((hf.differentiable (by norm_num) x).hasDerivAt).add
      ((((hasDerivAt_id x).sub_const a).mul
        ((hasDerivAt_const x b).sub (hasDerivAt_id x))).const_mul ε)
    convert hD.deriv using 1
    · congr 1
    · simp only [Pi.sub_apply, id_eq]
      ring
  have hgsecond : deriv (deriv g) c = deriv (deriv f) c - 2 * ε := by
    rw [hgderiv]
    have hD := (hf.differentiable_deriv_two c).hasDerivAt.add
      (((hasDerivAt_const c (a + b)).sub ((hasDerivAt_id c).const_mul 2)).const_mul ε)
    convert hD.deriv using 1
    · congr 1
    · ring
  have hmin := second_deriv_nonneg_of_localMin
    (hcm.isLocalMin (Icc_mem_nhds hca hcb)) hgc.continuousAt
  rw [hgsecond] at hmin
  linarith only [hmin, hsecond c hfcneg, hε]

/-- Gauge reflection and actual Cauchy uniqueness exclude a nontrivial gauge
profile with both value and first derivative zero at one time. -/
theorem gauge_eq_zero_of_double_zero
    (κ : ℝ) (Ψ A : ℝ → ℝ) (t₀ : ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ t : ℝ,
      deriv (deriv Ψ) t = κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + A t ^ 2) ∧
      deriv (deriv A) t = Ψ t ^ 2 * A t)
    (hA₀ : A t₀ = 0) (hdA₀ : deriv A t₀ = 0) : A = 0 := by
  have hnegode : ∀ t : ℝ,
      deriv (deriv Ψ) t = κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + (-A) t ^ 2) ∧
      deriv (deriv (-A)) t = Ψ t ^ 2 * (-A) t := by
    intro t
    constructor
    · simpa only [Pi.neg_apply, neg_sq] using (hode t).1
    · simpa only [deriv.neg', deriv.fun_neg, Pi.neg_apply, mul_neg] using
        congrArg Neg.neg (hode t).2
  have hsame := CHMOIVP.profiles_unique_of_same_cauchy_data κ Ψ A Ψ (-A) t₀
    hΨ hA hΨ hA.neg hode hnegode rfl rfl
    (by simp only [Pi.neg_apply, hA₀, neg_zero])
    (by simp only [deriv.neg, hdA₀, neg_zero])
  funext t
  have heq := congrFun hsame.2 t
  change A t = -A t at heq
  change A t = 0
  linarith only [heq]

/-- Actual global CHMO solutions with the gauge endpoint data have positive
gauge value and slope, and nonnegative gauge curvature. The scalar endpoint
is not required for this stronger conditional result. -/
theorem gauge_positive
    (κ h : ℝ) (Ψ A : ℝ → ℝ) (hh : 0 < h)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hode : ∀ t : ℝ,
      deriv (deriv Ψ) t = κ ^ 2 * Ψ t * (Ψ t ^ 2 - 1 + A t ^ 2) ∧
      deriv (deriv A) t = Ψ t ^ 2 * A t)
    (hleft : Tendsto A atBot (𝓝 0))
    (hrightderiv : Tendsto (deriv A) atTop (𝓝 h)) :
    ∀ x : ℝ, 0 < A x ∧ 0 < deriv A x ∧ 0 ≤ deriv (deriv A) x := by
  have hright : Tendsto A atTop atTop :=
    tendsto_atTop_of_deriv_limit_pos (hA.differentiable (by norm_num)) hh hrightderiv
  have hnonneg : ∀ x : ℝ, 0 ≤ A x :=
    nonneg_of_left_zero_right_infty hA hleft hright (fun x hx => by
      rw [(hode x).2]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Ψ x)) hx.le)
  have hpos : ∀ x : ℝ, 0 < A x := by
    intro x
    by_contra hn
    have hAx : A x = 0 := le_antisymm (le_of_not_gt hn) (hnonneg x)
    have hm : IsLocalMin A x := by
      apply Filter.Eventually.of_forall
      intro y
      rw [hAx]
      exact hnonneg y
    have hzero := gauge_eq_zero_of_double_zero κ Ψ A x hΨ hA hode hAx hm.deriv_eq_zero
    have hzero' : A = (fun _ : ℝ => (0 : ℝ)) := by
      funext t
      simpa only [Pi.zero_apply] using congrFun hzero t
    apply not_tendsto_const_atTop (0 : ℝ) (atTop : Filter ℝ)
    rw [hzero'] at hright
    exact hright
  have hcurv : ∀ x : ℝ, 0 ≤ deriv (deriv A) x := fun x => by
    rw [(hode x).2]
    exact mul_nonneg (sq_nonneg (Ψ x)) (hnonneg x)
  have hconv : ConvexOn ℝ univ A := convexOn_univ_of_deriv2_nonneg
    (hA.differentiable (by norm_num)) hA.differentiable_deriv_two hcurv
  intro x
  have hevent : ∀ᶠ y in atBot, A y < A x :=
    hleft.eventually (eventually_lt_nhds (hpos x))
  obtain ⟨y, hyA, hyx⟩ := (hevent.and (eventually_lt_atBot x)).exists
  have hslpos : 0 < slope A y x := by
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hyA) (sub_pos.mpr hyx)
  have hslle : slope A y x ≤ deriv A x :=
    hconv.slope_le_deriv (mem_univ y) (mem_univ x) hyx
      (hA.differentiable (by norm_num) x)
  exact ⟨hpos x, hslpos.trans_le hslle, hcurv x⟩

end GiantVortex.CHMOGauge

end
