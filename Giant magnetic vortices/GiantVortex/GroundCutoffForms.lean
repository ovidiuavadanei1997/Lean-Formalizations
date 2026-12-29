module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two compact-support identities in Lemma 3.7. The test functions in
the positive representation only require one continuous derivative. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace GiantVortex.GroundCutoff

private theorem integral_eq_of_compact_deriv {F G H : ℝ → ℝ}
    (hG : Integrable G) (hH : ContDiff ℝ 1 H) (hcompact : HasCompactSupport H)
    (heq : ∀ x, F x = G x + deriv H x) :
    (∫ x, F x) = ∫ x, G x := by
  have he := hasCompactSupport_iff_eventuallyEq.mp hcompact
  rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop] at he
  have hb : Tendsto H atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (show H =ᶠ[atBot] 0 from he.1).symm
  have ht : Tendsto H atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (show H =ᶠ[atTop] 0 from he.2).symm
  have hi : Integrable (deriv H) :=
    (hH.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcompact.deriv
  have hz := integral_of_hasDerivAt_of_tendsto
    (fun x => (hH.differentiable one_ne_zero x).hasDerivAt) hi hb ht
  rw [funext heq, integral_add hG hi, hz, sub_self, add_zero]

private theorem scalar_square {p v : ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hv : ContDiff ℝ 1 v) (x : ℝ) (hne : p x ≠ 0) :
    deriv v x ^ 2 + deriv (deriv p) x / p x * v x ^ 2 =
      p x ^ 2 * deriv (v / p) x ^ 2 +
        deriv (fun y => deriv p y / p y * v y ^ 2) x := by
  have hpx := (hp.differentiable (by decide) x).hasDerivAt
  have hdpx := (hp.differentiable_deriv_two x).hasDerivAt
  have hvx := (hv.differentiable one_ne_zero x).hasDerivAt
  rw [(hvx.div hpx hne).deriv, ((hdpx.fun_div hpx hne).fun_mul (hvx.fun_pow 2)).deriv]
  field_simp
  ring

private theorem coupling_square (c p q v w : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    c * q / p * v ^ 2 + c * p / q * w ^ 2 - 2 * c * v * w =
      c * p * q * (v / p - w / q) ^ 2 := by
  field_simp
  ring

private theorem compact_ratio {v : ℝ → ℝ} (hv : HasCompactSupport v) (p : ℝ → ℝ) :
    HasCompactSupport (v / p) := by
  apply hv.mono
  intro x hx hzero
  exact hx (by simp only [Pi.div_apply, hzero, zero_div])

private theorem compact_weighted_square (w : ℝ → ℝ) {v : ℝ → ℝ} (hv : HasCompactSupport v) :
    HasCompactSupport (fun x => w x * v x ^ 2) := by
  apply hv.mono
  intro x hx hzero
  exact hx (by simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero])

private theorem boundary {v p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (hne : ∀ x, p x ≠ 0) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun y => deriv p y / p y * v y ^ 2) :=
  ((hp.deriv' (n := 1)).div (hp.of_le (by decide)) hne).mul (hv.pow 2)

private theorem squares_integrable {p q c v w : ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hp' : ∀ x, p x ≠ 0) (hq' : ∀ x, q x ≠ 0) (hc : Continuous c)
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hv' : HasCompactSupport v) (hw' : HasCompactSupport w) :
    Integrable (fun x => 2 * p x ^ 2 * deriv (v / p) x ^ 2) ∧
    Integrable (fun x => q x ^ 2 * deriv (w / q) x ^ 2) ∧
    Integrable (fun x => c x * p x * q x * (v x / p x - w x / q x) ^ 2) := by
  have hr := hv.div (hp.of_le (by decide)) hp'
  have hs := hw.div (hq.of_le (by decide)) hq'
  have hrc := compact_ratio hv' p
  have hsc := compact_ratio hw' q
  have h₁ := (((continuous_const (y := (2 : ℝ))).fun_mul (hp.continuous.fun_pow 2)).fun_mul
    ((hr.continuous_deriv le_rfl).fun_pow 2)).integrable_of_hasCompactSupport
      (μ := volume) (compact_weighted_square (fun x => 2 * p x ^ 2) hrc.deriv)
  have h₂ := ((hq.continuous.fun_pow 2).fun_mul
    ((hs.continuous_deriv le_rfl).fun_pow 2)).integrable_of_hasCompactSupport
      (μ := volume) (compact_weighted_square (fun x => q x ^ 2) hsc.deriv)
  have h₃ := (((hc.fun_mul hp.continuous).fun_mul hq.continuous).fun_mul
    ((hr.continuous.fun_sub hs.continuous).fun_pow 2)).integrable_of_hasCompactSupport
      (μ := volume) (compact_weighted_square (fun x => c x * p x * q x) (hrc.sub hsc))
  exact ⟨h₁, h₂, h₃⟩

private theorem integrated_squares {p q A B c v w : ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hp' : ∀ x, p x ≠ 0) (hq' : ∀ x, q x ≠ 0) (hc : Continuous c)
    (hground : ∀ x, 2 * deriv (deriv p) x = A x * p x - c x * q x ∧
      deriv (deriv q) x = B x * q x - c x * p x)
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hv' : HasCompactSupport v) (hw' : HasCompactSupport w) :
    Integrable (fun x => 2 * p x ^ 2 * deriv (v / p) x ^ 2 +
      q x ^ 2 * deriv (w / q) x ^ 2 +
      c x * p x * q x * (v x / p x - w x / q x) ^ 2) ∧
    (∫ x, 2 * deriv v x ^ 2 + deriv w x ^ 2 + A x * v x ^ 2 + B x * w x ^ 2 -
      2 * c x * v x * w x) =
    ∫ x, 2 * p x ^ 2 * deriv (v / p) x ^ 2 + q x ^ 2 * deriv (w / q) x ^ 2 +
      c x * p x * q x * (v x / p x - w x / q x) ^ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := squares_integrable hp hq hp' hq' hc hv hw hv' hw'
  have hi := (h₁.fun_add h₂).fun_add h₃
  refine ⟨hi, ?_⟩
  let L : ℝ → ℝ := fun y => deriv p y / p y * v y ^ 2
  let R : ℝ → ℝ := fun y => deriv q y / q y * w y ^ 2
  have hL : ContDiff ℝ 1 L := boundary hp hp' hv
  have hR : ContDiff ℝ 1 R := boundary hq hq' hw
  have hcompact : HasCompactSupport (fun y => 2 * L y + R y) :=
    (compact_weighted_square (deriv p / p) hv').mul_left (f := fun _ => 2) |>.add
      (compact_weighted_square (deriv q / q) hw')
  apply integral_eq_of_compact_deriv hi ((contDiff_const.mul hL).add hR) hcompact
  intro x
  have hA : A x = 2 * (deriv (deriv p) x / p x) + c x * q x / p x := by
    field_simp [hp' x]
    linarith only [(hground x).1]
  have hB : B x = deriv (deriv q) x / q x + c x * p x / q x := by
    field_simp [hq' x]
    linarith only [(hground x).2]
  have hdL := (hL.differentiable one_ne_zero x).hasDerivAt
  have hdR := (hR.differentiable one_ne_zero x).hasDerivAt
  rw [((hdL.const_mul 2).fun_add hdR).deriv, hA, hB]
  dsimp only [L, R]
  linarith only [scalar_square hp hv x (hp' x), scalar_square hq hw x (hq' x),
    coupling_square (c x) (p x) (q x) (v x) (w x) (hp' x) (hq' x)]

/-- The compact-support identity, both as an integral of a sum and as
the three separate nonnegative integrals of the positive representation. -/
theorem positive_representation {p q A B c v w : ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hp' : ∀ x, 0 < p x) (hq' : ∀ x, 0 < q x) (hc : Continuous c) (hc' : ∀ x, 0 < c x)
    (hground : ∀ x, 2 * deriv (deriv p) x = A x * p x - c x * q x ∧
      deriv (deriv q) x = B x * q x - c x * p x)
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hv' : HasCompactSupport v) (hw' : HasCompactSupport w) :
    let Q := ∫ x, 2 * deriv v x ^ 2 + deriv w x ^ 2 + A x * v x ^ 2 + B x * w x ^ 2 -
      2 * c x * v x * w x
    let F := fun x => p x ^ 2 * deriv (v / p) x ^ 2
    let G := fun x => q x ^ 2 * deriv (w / q) x ^ 2
    let H := fun x => c x * p x * q x * (v x / p x - w x / q x) ^ 2
    Integrable (fun x => 2 * p x ^ 2 * deriv (v / p) x ^ 2 + G x + H x) ∧
    Q = (∫ x, 2 * p x ^ 2 * deriv (v / p) x ^ 2 + G x + H x) ∧
    Q = 2 * (∫ x, F x) + (∫ x, G x) + (∫ x, H x) ∧ 0 ≤ Q := by
  intro Q F G H
  have hpne := fun x => (hp' x).ne'
  have hqne := fun x => (hq' x).ne'
  obtain ⟨hi, he⟩ := integrated_squares hp hq hpne hqne hc hground hv hw hv' hw'
  obtain ⟨h₁, h₂, h₃⟩ := squares_integrable hp hq hpne hqne hc hv hw hv' hw'
  refine ⟨hi, he, ?_, ?_⟩
  · unfold Q
    rw [he, integral_add (h₁.fun_add h₂) h₃, integral_add h₁ h₂]
    have hF : (fun x => 2 * p x ^ 2 * deriv (v / p) x ^ 2) = fun x => 2 * F x :=
      funext fun _ => mul_assoc _ _ _
    rw [hF, integral_const_mul]
  · unfold Q
    rw [he]
    exact integral_nonneg fun x =>
      add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_pos (mul_pos (hc' x) (hp' x)) (hq' x)).le (sq_nonneg _))

private theorem scalar_cutoff {χ v : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hv : ContDiff ℝ 2 v) (x : ℝ) :
    deriv (χ * v) x ^ 2 + χ x ^ 2 * v x * deriv (deriv v) x =
      deriv χ x ^ 2 * v x ^ 2 + deriv (fun y => χ y ^ 2 * v y * deriv v y) x := by
  have hdχ := (hχ.differentiable one_ne_zero x).hasDerivAt
  have hdv := (hv.differentiable (by decide) x).hasDerivAt
  have hddv := (hv.differentiable_deriv_two x).hasDerivAt
  rw [(hdχ.mul hdv).deriv, (((hdχ.fun_pow 2).fun_mul hdv).fun_mul hddv).deriv]
  ring

private theorem compact_test {χ : ℝ → ℝ} (hχ : HasCompactSupport χ) (v : ℝ → ℝ) :
    HasCompactSupport (fun y => χ y ^ 2 * v y * deriv v y) := by
  apply hχ.mono
  intro x hx hz
  exact hx (by simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul])

/-- Test the symmetric system against χ²(v,w). The total derivative
of χ²(2vv′ + ww′) accounts for every term except the cutoff error. -/
theorem cutoff_identity {A B c χ v w : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hjacobi : ∀ x, 2 * deriv (deriv v) x = A x * v x - c x * w x ∧
      deriv (deriv w) x = B x * w x - c x * v x)
    (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) :
    (∫ x, 2 * deriv (χ * v) x ^ 2 + deriv (χ * w) x ^ 2 + A x * (χ * v) x ^ 2 +
      B x * (χ * w) x ^ 2 - 2 * c x * (χ * v) x * (χ * w) x) =
    ∫ x, deriv χ x ^ 2 * (2 * v x ^ 2 + w x ^ 2) := by
  have hi : Integrable (fun x => deriv χ x ^ 2 * (2 * v x ^ 2 + w x ^ 2)) := by
    apply Continuous.integrable_of_hasCompactSupport
      (((hχ.continuous_deriv le_rfl).fun_pow 2).fun_mul
        ((continuous_const.fun_mul (hv.continuous.fun_pow 2)).fun_add (hw.continuous.fun_pow 2)))
    exact (hs.deriv.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)).mul_right
      (f' := fun x => 2 * v x ^ 2 + w x ^ 2)
  let L : ℝ → ℝ := fun y => χ y ^ 2 * v y * deriv v y
  let R : ℝ → ℝ := fun y => χ y ^ 2 * w y * deriv w y
  have hL : ContDiff ℝ 1 L :=
    ((hχ.pow 2).mul (hv.of_le (by decide))).mul (hv.deriv' (n := 1))
  have hR : ContDiff ℝ 1 R :=
    ((hχ.pow 2).mul (hw.of_le (by decide))).mul (hw.deriv' (n := 1))
  have hcompact : HasCompactSupport (fun y => 2 * L y + R y) :=
    ((compact_test hs v).mul_left (f := fun _ => 2)).add (compact_test hs w)
  apply integral_eq_of_compact_deriv hi ((contDiff_const.mul hL).add hR) hcompact
  intro x
  have hdL := (hL.differentiable one_ne_zero x).hasDerivAt
  have hdR := (hR.differentiable one_ne_zero x).hasDerivAt
  rw [((hdL.const_mul 2).fun_add hdR).deriv]
  have hvx := scalar_cutoff hχ hv x
  have hwx := scalar_cutoff hχ hw x
  have hvxx : deriv (deriv v) x = (A x * v x - c x * w x) / 2 := by
    linarith only [(hjacobi x).1]
  rw [hvxx] at hvx
  rw [(hjacobi x).2] at hwx
  dsimp only [L, R, Pi.mul_apply]
  linarith only [hvx, hwx]

end GiantVortex.GroundCutoff

end
