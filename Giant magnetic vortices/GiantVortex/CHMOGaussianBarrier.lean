module

public import GiantVortex.CHMOExponentialBarrier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian comparison from an actual quadratic curvature inequality

The finite comparison checks positive maxima of f−B. It does not assert a
constant-coefficient curvature inequality for f−B at negative values. Sending
the finite right boundary to infinity removes the growing auxiliary term.
No function or derivative endpoint is a hypothesis of the Gaussian estimate.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.CHMOBarrier

/-- A finite maximum principle requiring strict positive curvature only at
positive values, rather than imposing any inequality at negative values. -/
theorem nonpos_of_pos_second_deriv_at_positive {u : ℝ → ℝ} {a b : ℝ}
    (hu : Continuous u)
    (hcurve : ∀ x ∈ Ioo a b, 0 < u x → 0 < deriv (deriv u) x)
    (ha : u a ≤ 0) (hb : u b ≤ 0) : ∀ x ∈ Icc a b, u x ≤ 0 := by
  intro x hx
  by_contra hn
  have hxpos : 0 < u x := lt_of_not_ge hn
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hu.continuousOn
  have hcpos : 0 < u c := hxpos.trans_le (hmax hx)
  have hac : a < c := by
    apply lt_of_le_of_ne hc.1
    intro heq
    exact hcpos.not_ge (heq ▸ ha)
  have hcb : c < b := by
    apply lt_of_le_of_ne hc.2
    intro heq
    exact hcpos.not_ge (heq.symm ▸ hb)
  have hnonpos := CHMOGauge.second_deriv_nonpos_of_localMax
    (hmax.isLocalMax (Icc_mem_nhds hac hcb)) hu.continuousAt
  exact (hcurve c ⟨hac, hcb⟩ hcpos).not_ge hnonpos

/-- The literal finite Gaussian-plus-growing-exponential barrier. -/
@[expose] noncomputable def gaussianBoundaryBarrier (q a T c M x : ℝ) : ℝ :=
  c * Real.exp (-q * (x ^ 2 - a ^ 2) / 2) + M * Real.exp (q * a * (x - T))

theorem contDiff_gaussianBoundaryBarrier (q a T c M : ℝ) :
    ContDiff ℝ 2 (gaussianBoundaryBarrier q a T c M) := by
  unfold gaussianBoundaryBarrier
  fun_prop

private noncomputable def gaussianFactor (q a x : ℝ) : ℝ :=
  Real.exp (-q * (x ^ 2 - a ^ 2) / 2)

private theorem hasDerivAt_gaussianFactor (q a x : ℝ) :
    HasDerivAt (gaussianFactor q a) (-q * x * gaussianFactor q a x) x := by
  have h := (((((hasDerivAt_id x).fun_pow 2).sub_const (a ^ 2)).const_mul (-q)).div_const 2).exp
  unfold gaussianFactor
  simp only [id_eq] at h
  convert h using 1
  ring

private theorem hasDerivAt_exp_shift (r T x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (r * (t - T)))
      (r * Real.exp (r * (x - T))) x := by
  have h := (((hasDerivAt_id x).sub_const T).const_mul r).exp
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

private theorem hasDerivAt_gaussianBoundaryBarrier (q a T c M x : ℝ) :
    HasDerivAt (gaussianBoundaryBarrier q a T c M)
      ((-q * c * x) * gaussianFactor q a x +
        (q * a * M) * Real.exp (q * a * (x - T))) x := by
  have h := ((hasDerivAt_gaussianFactor q a x).const_mul c).fun_add
    ((hasDerivAt_exp_shift (q * a) T x).const_mul M)
  unfold gaussianBoundaryBarrier
  unfold gaussianFactor at h ⊢
  convert h using 1
  ring

/-- The actual second derivative of the finite comparison function. -/
theorem second_deriv_gaussianBoundaryBarrier (q a T c M x : ℝ) :
    deriv (deriv (gaussianBoundaryBarrier q a T c M)) x =
      (q ^ 2 * x ^ 2 - q) * c * Real.exp (-q * (x ^ 2 - a ^ 2) / 2) +
        q ^ 2 * a ^ 2 * M * Real.exp (q * a * (x - T)) := by
  have hd : deriv (gaussianBoundaryBarrier q a T c M) = fun t =>
      (-q * c * t) * gaussianFactor q a t +
        (q * a * M) * Real.exp (q * a * (t - T)) :=
    funext fun t => (hasDerivAt_gaussianBoundaryBarrier q a T c M t).deriv
  rw [hd]
  have h := ((((hasDerivAt_id x).const_mul (-q * c)).fun_mul
    (hasDerivAt_gaussianFactor q a x)).fun_add
      ((hasDerivAt_exp_shift (q * a) T x).const_mul (q * a * M))).deriv
  calc
    _ = (-q * c) * gaussianFactor q a x + (-q * c * x) * (-q * x * gaussianFactor q a x) +
        (q * a * M) * (q * a * Real.exp (q * a * (x - T))) := by
      simpa only [id_eq, mul_one] using h
    _ = _ := by unfold gaussianFactor; ring

/-- The literal finite barrier is a subsolution of the quadratic-potential
operator on x≥a>0. The nonnegative coefficients are actual boundary data. -/
theorem second_deriv_gaussianBoundaryBarrier_le {q a T c M x : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hax : a ≤ x) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    deriv (deriv (gaussianBoundaryBarrier q a T c M)) x ≤
      q ^ 2 * x ^ 2 * gaussianBoundaryBarrier q a T c M x := by
  rw [second_deriv_gaussianBoundaryBarrier]
  unfold gaussianBoundaryBarrier
  have hG : 0 ≤ q * c * Real.exp (-q * (x ^ 2 - a ^ 2) / 2) :=
    mul_nonneg (mul_nonneg hq.le hc) (Real.exp_pos _).le
  have hx2 : 0 ≤ x ^ 2 - a ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hax) (show 0 ≤ x + a by linarith only [ha, hax])
    nlinarith only [hm]
  have hE : 0 ≤ q ^ 2 * (x ^ 2 - a ^ 2) * M * Real.exp (q * a * (x - T)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg q) hx2) hM) (Real.exp_pos _).le
  nlinarith only [hG, hE]

private theorem second_deriv_sub {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun t => f t - g t)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have hd : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t :=
    funext fun t => deriv_fun_sub (hf.differentiable (by norm_num) t)
      (hg.differentiable (by norm_num) t)
  rw [hd]
  exact deriv_fun_sub (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)

/-- Finite Gaussian comparison using only actual quadratic curvature,
endpoint bounds and nonnegative boundary coefficients. -/
theorem le_gaussianBoundaryBarrier_on_Icc {f : ℝ → ℝ} {q a T M : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hf : ContDiff ℝ 2 f)
    (hcurve : ∀ t ∈ Ioo a T, q ^ 2 * t ^ 2 * f t ≤ deriv (deriv f) t)
    (hfa : 0 ≤ f a) (hM : 0 ≤ M) (hfT : f T ≤ M) :
    ∀ x ∈ Icc a T, f x ≤ gaussianBoundaryBarrier q a T (f a) M x := by
  let B : ℝ → ℝ := gaussianBoundaryBarrier q a T (f a) M
  have hB : ContDiff ℝ 2 B := contDiff_gaussianBoundaryBarrier q a T (f a) M
  have hpositive : ∀ t ∈ Ioo a T, 0 < f t - B t →
      0 < deriv (deriv (fun u => f u - B u)) t := by
    intro t ht hv
    have htpos : 0 < t := ha.trans ht.1
    have hsub : deriv (deriv B) t ≤ q ^ 2 * t ^ 2 * B t :=
      second_deriv_gaussianBoundaryBarrier_le (T := T) hq ha ht.1.le hfa hM
    have hineq : q ^ 2 * t ^ 2 * (f t - B t) ≤ deriv (deriv f) t - deriv (deriv B) t := by
      nlinarith only [hcurve t ht, hsub]
    rw [second_deriv_sub hf hB]
    exact (mul_pos (mul_pos (sq_pos_of_pos hq) (sq_pos_of_pos htpos)) hv).trans_le hineq
  have hleft : f a - B a ≤ 0 := by
    dsimp only [B, gaussianBoundaryBarrier]
    simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
    have hp := mul_nonneg hM (Real.exp_pos (q * a * (a - T))).le
    linarith only [hp]
  have hright : f T - B T ≤ 0 := by
    dsimp only [B, gaussianBoundaryBarrier]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hp := mul_nonneg hfa (Real.exp_pos (-q * (T ^ 2 - a ^ 2) / 2)).le
    linarith only [hfT, hp]
  have hcomp := nonpos_of_pos_second_deriv_at_positive
    (hf.continuous.sub hB.continuous) hpositive hleft hright
  intro x hx
  exact sub_nonpos.mp (hcomp x hx)

/-- The sharp Gaussian upper bound follows from an actual bounded
nonnegative C² supersolution. No endpoint or derivative limit is an input. -/
theorem le_gaussian_of_bounded_nonneg_curvature {f : ℝ → ℝ} {q a M : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hf : ContDiff ℝ 2 f)
    (hbound : ∀ t ≥ a, 0 ≤ f t ∧ f t ≤ M)
    (hcurve : ∀ t ≥ a, q ^ 2 * t ^ 2 * f t ≤ deriv (deriv f) t) :
    ∀ x ≥ a, f x ≤ f a * Real.exp (-q * (x ^ 2 - a ^ 2) / 2) := by
  intro x hx
  have hfa := (hbound a le_rfl).1
  have hM : 0 ≤ M := hfa.trans (hbound a le_rfl).2
  have hqa : 0 < q * a := mul_pos hq ha
  have hexp : Tendsto (fun T : ℝ => Real.exp (-(q * a) * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hqa))
  have hlim : Tendsto (fun T : ℝ => gaussianBoundaryBarrier q a T (f a) M x)
      atTop (𝓝 (f a * Real.exp (-q * (x ^ 2 - a ^ 2) / 2))) := by
    have h := (hexp.const_mul (M * Real.exp (q * a * x))).const_add
      (f a * Real.exp (-q * (x ^ 2 - a ^ 2) / 2))
    simp only [mul_zero, add_zero] at h
    convert h using 1
    funext T
    unfold gaussianBoundaryBarrier
    rw [show q * a * (x - T) = q * a * x + -(q * a) * T by ring, Real.exp_add]
    ring
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop x] with T hT
  exact le_gaussianBoundaryBarrier_on_Icc hq ha hf
    (fun t ht => hcurve t ht.1.le) hfa hM (hbound T (hx.trans hT)).2 x ⟨hx, hT⟩

end GiantVortex.CHMOBarrier

end
