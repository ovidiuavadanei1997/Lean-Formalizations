/-
Bounded cooperative Jacobi solutions are common constant multiples of an
actual positive solution. This ordinary flux/Riccati argument assumes no
endpoint, integrability or bound on the positive comparison solution.
The alternative route needs explicit source-topology ownership before any
source-facing theorem closure.
-/
module

public import GiantVortex.GlobalRiccati
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace GiantVortex.CooperativeLiouville

/-- Purely literal auxiliary expression. All applications below assume p>0. -/
private noncomputable def covariant (p z : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv z x - (deriv p x / p x) * z x

/-- The literal weighted Jacobi flux, on the same actual four profiles. -/
private noncomputable def flux (p q z₁ z₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * z₁ x * covariant p z₁ x + z₂ x * covariant q z₂ x

/-- The already implemented generic Riccati theorem, in pointwise form.
This wrapper adds no boundedness or endpoint premise. -/
private theorem global_riccati_zero {g : ℝ → ℝ} {K : ℝ}
    (hK : 0 < K) (hg : Differentiable ℝ g)
    (hr : ∀ x : ℝ, (g x) ^ 2 ≤ K * deriv g x) : ∀ x, g x = 0 := by
  have heq := GlobalRiccati.eq_zero_of_sq_le_mul_deriv hK hg hr
  intro x
  simpa only [Pi.zero_apply] using congrFun heq x

private theorem hasDerivAt_covariant {p z : ℝ → ℝ} {x : ℝ}
    (hp : ContDiff ℝ 2 p) (hz : ContDiff ℝ 2 z) (hpx : p x ≠ 0) :
    HasDerivAt (covariant p z)
      (deriv (deriv z) x - (deriv (deriv p) x / p x) * z x -
        (deriv p x / p x) * covariant p z x) x := by
  have hp₀ := (hp.differentiable (by norm_num) x).hasDerivAt
  have hp₁ := (hp.differentiable_deriv_two x).hasDerivAt
  have hz₀ := (hz.differentiable (by norm_num) x).hasDerivAt
  have hz₁ := (hz.differentiable_deriv_two x).hasDerivAt
  have hd := hz₁.fun_sub ((hp₁.fun_div hp₀ hpx).fun_mul hz₀)
  convert hd using 1
  · rfl
  · unfold covariant
    field_simp [hpx]
    ring

/-- Exact cooperative Jacobi identity. V₁,V₂,c may be arbitrary functions;
no derivative of a potential or coupling is used. All four profiles are the
actual C² solutions of the two displayed weighted systems. -/
private theorem hasDerivAt_flux
    (p q z₁ z₂ V₁ V₂ c : ℝ → ℝ)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hz₁ : ContDiff ℝ 2 z₁) (hz₂ : ContDiff ℝ 2 z₂)
    (hpne : ∀ x, p x ≠ 0) (hqne : ∀ x, q x ≠ 0)
    (hground : ∀ x,
      2 * deriv (deriv p) x = V₁ x * p x - c x * q x ∧
      deriv (deriv q) x = V₂ x * q x - c x * p x)
    (hjacobi : ∀ x,
      2 * deriv (deriv z₁) x = V₁ x * z₁ x - c x * z₂ x ∧
      deriv (deriv z₂) x = V₂ x * z₂ x - c x * z₁ x) (x : ℝ) :
    HasDerivAt (flux p q z₁ z₂)
      (2 * covariant p z₁ x ^ 2 + covariant q z₂ x ^ 2 +
        c x * p x * q x * (z₁ x / p x - z₂ x / q x) ^ 2) x := by
  have hd₁ := hasDerivAt_covariant hp hz₁ (hpne x)
  have hd₂ := hasDerivAt_covariant hq hz₂ (hqne x)
  have hz₁d := (hz₁.differentiable (by norm_num) x).hasDerivAt
  have hz₂d := (hz₂.differentiable (by norm_num) x).hasDerivAt
  have hd := ((hz₁d.fun_mul hd₁).const_mul 2).fun_add (hz₂d.fun_mul hd₂)
  have hddp : deriv (deriv p) x = (V₁ x * p x - c x * q x) / 2 := by
    linarith only [(hground x).1]
  have hddz₁ : deriv (deriv z₁) x = (V₁ x * z₁ x - c x * z₂ x) / 2 := by
    linarith only [(hjacobi x).1]
  convert hd using 1
  · funext t
    unfold flux
    ring
  · rw [hddp, hddz₁, (hground x).2, (hjacobi x).2]
    unfold covariant
    field_simp [hpne x, hqne x]
    ring

private theorem weighted_cauchy (s t a b : ℝ) :
    (2 * s * a + t * b) ^ 2 ≤ (2 * s ^ 2 + t ^ 2) * (2 * a ^ 2 + b ^ 2) := by
  nlinarith only [sq_nonneg (s * b - t * a)]

/-- Entire bounded solutions of an irreducible cooperative two-component
system are common constant multiples of any supplied positive solution.
No boundedness, endpoint, or logarithmic-derivative estimate on p,q is assumed. -/
theorem bounded_jacobi_proportional
    (p q z₁ z₂ V₁ V₂ c : ℝ → ℝ)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hz₁ : ContDiff ℝ 2 z₁) (hz₂ : ContDiff ℝ 2 z₂)
    (hppos : ∀ x, 0 < p x) (hqpos : ∀ x, 0 < q x) (hcpos : ∀ x, 0 < c x)
    (hground : ∀ x,
      2 * deriv (deriv p) x = V₁ x * p x - c x * q x ∧
      deriv (deriv q) x = V₂ x * q x - c x * p x)
    (hjacobi : ∀ x,
      2 * deriv (deriv z₁) x = V₁ x * z₁ x - c x * z₂ x ∧
      deriv (deriv z₂) x = V₂ x * z₂ x - c x * z₁ x)
    (hbounded : ∃ M : ℝ, ∀ x, |z₁ x| ≤ M ∧ |z₂ x| ≤ M) :
    ∃ a : ℝ, ∀ x, z₁ x = a * p x ∧ z₂ x = a * q x := by
  obtain ⟨M, hMbound⟩ := hbounded
  have hM : 0 ≤ M := (abs_nonneg (z₁ 0)).trans (hMbound 0).1
  have hpne : ∀ x, p x ≠ 0 := fun x => ne_of_gt (hppos x)
  have hqne : ∀ x, q x ≠ 0 := fun x => ne_of_gt (hqpos x)
  let G := flux p q z₁ z₂
  have hGd := hasDerivAt_flux p q z₁ z₂ V₁ V₂ c hp hq hz₁ hz₂ hpne hqne
    hground hjacobi
  have hGdiff : Differentiable ℝ G := fun x => (hGd x).differentiableAt
  have hr : ∀ x, G x ^ 2 ≤ (3 * M ^ 2 + 1) * deriv G x := by
    intro x
    let H : ℝ := 2 * covariant p z₁ x ^ 2 + covariant q z₂ x ^ 2
    have hH : 0 ≤ H := by dsimp only [H]; positivity
    have hC : 0 ≤ c x * p x * q x * (z₁ x / p x - z₂ x / q x) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (hcpos x).le (hppos x).le) (hqpos x).le)
        (sq_nonneg _)
    have hHd : H ≤ deriv G x := by
      rw [(hGd x).deriv]
      dsimp only [H]
      linarith only [hC]
    have hz₁sq : z₁ x ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (z₁ x)) hM).mpr (hMbound x).1
    have hz₂sq : z₂ x ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (z₂ x)) hM).mpr (hMbound x).2
    have hZ : 2 * z₁ x ^ 2 + z₂ x ^ 2 ≤ 3 * M ^ 2 := by
      nlinarith only [hz₁sq, hz₂sq]
    calc
      G x ^ 2 ≤ (2 * z₁ x ^ 2 + z₂ x ^ 2) * H :=
        weighted_cauchy (z₁ x) (z₂ x) (covariant p z₁ x) (covariant q z₂ x)
      _ ≤ (3 * M ^ 2) * H := mul_le_mul_of_nonneg_right hZ hH
      _ ≤ (3 * M ^ 2 + 1) * H := mul_le_mul_of_nonneg_right (by linarith) hH
      _ ≤ (3 * M ^ 2 + 1) * deriv G x :=
        mul_le_mul_of_nonneg_left hHd (by positivity)
  have hGzero : ∀ x, G x = 0 := global_riccati_zero (by positivity) hGdiff hr
  have hGfun : G = (fun _ => 0) := funext hGzero
  have hsum : ∀ x,
      2 * covariant p z₁ x ^ 2 + covariant q z₂ x ^ 2 +
        c x * p x * q x * (z₁ x / p x - z₂ x / q x) ^ 2 = 0 := by
    intro x
    have hh := (hGd x).deriv
    change deriv G x = _ at hh
    rw [hGfun, deriv_const] at hh
    exact hh.symm
  have hzero : ∀ x, covariant p z₁ x = 0 ∧ covariant q z₂ x = 0 ∧
      z₁ x / p x = z₂ x / q x := by
    intro x
    have hCpos : 0 < c x * p x * q x :=
      mul_pos (mul_pos (hcpos x) (hppos x)) (hqpos x)
    have hCnonneg : 0 ≤ (c x * p x * q x) * (z₁ x / p x - z₂ x / q x) ^ 2 :=
      mul_nonneg hCpos.le (sq_nonneg _)
    have ha : covariant p z₁ x ^ 2 = 0 := by
      nlinarith only [hsum x, sq_nonneg (covariant p z₁ x),
        sq_nonneg (covariant q z₂ x), hCnonneg]
    have hb : covariant q z₂ x ^ 2 = 0 := by
      nlinarith only [hsum x, sq_nonneg (covariant p z₁ x),
        sq_nonneg (covariant q z₂ x), hCnonneg]
    have hdiff : (z₁ x / p x - z₂ x / q x) ^ 2 = 0 := by
      have hprod : (c x * p x * q x) * (z₁ x / p x - z₂ x / q x) ^ 2 = 0 := by
        nlinarith only [hsum x, ha, hb]
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hCpos)
    exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb,
      sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)⟩
  have hratio : ∀ x, HasDerivAt (fun t => z₁ t / p t) 0 x := by
    intro x
    have hd := (hz₁.differentiable (by norm_num) x).hasDerivAt.fun_div
      (hp.differentiable (by norm_num) x).hasDerivAt (hpne x)
    have hnum : deriv z₁ x * p x - z₁ x * deriv p x = 0 := by
      calc
        deriv z₁ x * p x - z₁ x * deriv p x = covariant p z₁ x * p x := by
          unfold covariant
          field_simp [hpne x]
        _ = 0 := by rw [(hzero x).1, zero_mul]
    simpa only [hnum, zero_div] using hd
  have hratioDiff : Differentiable ℝ (fun t => z₁ t / p t) :=
    fun x => (hratio x).differentiableAt
  let a : ℝ := z₁ 0 / p 0
  refine ⟨a, ?_⟩
  intro x
  have hc : z₁ x / p x = a :=
    is_const_of_deriv_eq_zero hratioDiff (fun t => (hratio t).deriv) x 0
  have hc₂ : z₂ x / q x = a := (hzero x).2.2.symm.trans hc
  exact ⟨(div_eq_iff (hpne x)).mp hc, (div_eq_iff (hqne x)).mp hc₂⟩

end GiantVortex.CooperativeLiouville

end
