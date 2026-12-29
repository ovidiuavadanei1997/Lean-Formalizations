module

public import GiantVortex.PrivateGaussianMomentsBounds
public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual coupling quotients and damped multipliers have common Gaussian
envelopes. The coefficient and raw density bounds are explicit natural
producer boundaries; no actual physical coefficient family is assumed here. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.CouplingEtaGaussianEnvelopes

open PrivateGaussianMoments

private theorem density_square_product (a k : ℝ) {x : ℝ} (hx : 0 < x) :
    density a (k / 2) x ^ 2 * density (2 * a) k x = density (4 * a) (2 * k) x := by
  have hp : x ^ a * x ^ a * x ^ (2 * a) = x ^ (4 * a) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have he : exp (-(k / 2) * x ^ 2) * exp (-(k / 2) * x ^ 2) * exp (-k * x ^ 2) =
      exp (-(2 * k) * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  dsimp only [density]
  calc
    (x ^ a * exp (-(k / 2) * x ^ 2)) ^ 2 * (x ^ (2 * a) * exp (-k * x ^ 2)) =
        (x ^ a * x ^ a * x ^ (2 * a)) *
          (exp (-(k / 2) * x ^ 2) * exp (-(k / 2) * x ^ 2) * exp (-k * x ^ 2)) := by ring
    _ = _ := by rw [hp, he]

/-- The lower reference comparison first produces genuine D positivity.
The exact quotient bound retains the full inverse-square amplitude L^-2. -/
theorem coupling_quotient_density_bound {a k x L F D c p : ℝ}
    (hx : 0 < x) (hL : 0 < L) (hF : 0 ≤ F)
    (hlower : L * density a (k / 2) x ≤ D)
    (hforce : |D * c * p| ≤ F * density (4 * a) (2 * k) x) :
    0 < D ∧ |c * p / D| ≤ (L ^ 2)⁻¹ * F * density (2 * a) k x := by
  have hρ : 0 < density a (k / 2) x := density_pos _ _ hx
  have hbase : 0 < L * density a (k / 2) x := mul_pos hL hρ
  have hD : 0 < D := hbase.trans_le hlower
  have hs : (L * density a (k / 2) x) ^ 2 ≤ D ^ 2 :=
    (sq_le_sq₀ hbase.le hD.le).2 hlower
  have heq : |c * p / D| = |D * c * p| / D ^ 2 := by
    simp only [abs_div, abs_mul, abs_of_pos hD]
    field_simp [hD.ne']
  refine ⟨hD, ?_⟩
  calc
    |c * p / D| = |D * c * p| / D ^ 2 := heq
    _ ≤ (F * density (4 * a) (2 * k) x) / D ^ 2 :=
      div_le_div_of_nonneg_right hforce (sq_nonneg D)
    _ ≤ (F * density (4 * a) (2 * k) x) / (L * density a (k / 2) x) ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hF (density_pos _ _ hx).le)
        (sq_pos_of_pos hbase) hs
    _ = (L ^ 2)⁻¹ * F * density (2 * a) k x := by
      rw [← density_square_product a k hx, mul_pow]
      field_simp [hL.ne', hρ.ne']

/-- One literal d=klo/4 and one positive Q precede every spectral value,
coordinate and coefficient. The damped multiplier has a genuine uniform
output tail, derived from the raw density envelope, without BCF premises. -/
theorem exists_common_eta_gaussian_envelopes {klo L F B : ℝ}
    (hklo : 0 < klo) (hL : 0 < L) (hF : 0 ≤ F) (hB : 0 ≤ B) :
    ∃ d Q : ℝ, d = klo / 4 ∧ 0 < d ∧ 0 < Q ∧
      (∀ k ∈ Icc klo 2, ∀ x : ℝ, 1 ≤ x → ∀ D c p : ℝ,
        L * density ((k - 1) / 2) (k / 2) x ≤ D →
        |D * c * p| ≤ F * density (4 * ((k - 1) / 2)) (2 * k) x →
        |c * p / D| ≤ Q * exp (-(2 * d) * x ^ 2)) ∧
      (∀ k ∈ Icc klo 2, ∀ x : ℝ, 1 ≤ x → ∀ σ : ℝ,
        |σ| ≤ B * density (k - 3) k x →
        |σ * exp (d * x ^ 2)| ≤ B * exp (-d * x ^ 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧
        ∀ k ∈ Icc klo 2, ∀ x : ℝ, M ≤ x → ∀ σ : ℝ,
          |σ| ≤ B * density (k - 3) k x → |σ * exp (d * x ^ 2)| ≤ ε) := by
  let d : ℝ := klo / 4
  have hd : 0 < d := div_pos hklo (by norm_num)
  have hdk : 2 * d < klo := by dsimp only [d]; linarith only [hklo]
  let A : ℝ := (L ^ 2)⁻¹ * F
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.mpr (sq_nonneg L)) hF
  obtain ⟨Q, hQ, hpoly⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound
    1 (show 0 < A + 1 by linarith only [hA]) hdk
  have hq : ∀ k ∈ Icc klo 2, ∀ x : ℝ, 1 ≤ x → ∀ D c p : ℝ,
      L * density ((k - 1) / 2) (k / 2) x ≤ D →
      |D * c * p| ≤ F * density (4 * ((k - 1) / 2)) (2 * k) x →
      |c * p / D| ≤ Q * exp (-(2 * d) * x ^ 2) := by
    intro k hk x hx D c p hlower hforce
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hb := (coupling_quotient_density_bound hxpos hL hF hlower hforce).2
    have hr : x ^ (2 * ((k - 1) / 2)) ≤ x := by
      rw [show 2 * ((k - 1) / 2) = k - 1 by ring]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
        (show k - 1 ≤ 1 by linarith only [hk.2])
    have he : exp (-k * x ^ 2) ≤ exp (-klo * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hk.1 (sq_nonneg x))
    have hxroot : x ≤ Real.sqrt (1 + x ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg x])
    calc
      |c * p / D| ≤ A * density (2 * ((k - 1) / 2)) k x := hb
      _ ≤ A * (x * exp (-klo * x ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hr he (Real.exp_pos _).le hxpos.le) hA
      _ ≤ (A + 1) * Real.sqrt (1 + x ^ 2) ^ 1 * exp (-klo * x ^ 2) := by
        rw [pow_one]
        have hm := mul_le_mul (show A ≤ A + 1 by linarith) hxroot hxpos.le
          (show 0 ≤ A + 1 by linarith only [hA])
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ ≤ Q * exp (-(2 * d) * x ^ 2) := hpoly x
  have hsigma : ∀ k ∈ Icc klo 2, ∀ x : ℝ, 1 ≤ x → ∀ σ : ℝ,
      |σ| ≤ B * density (k - 3) k x →
      |σ * exp (d * x ^ 2)| ≤ B * exp (-d * x ^ 2) := by
    intro k hk x hx σ hσ
    have hr : x ^ (k - 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx
      (by linarith only [hk.2])
    have he : exp (-k * x ^ 2 + d * x ^ 2) ≤ exp (-d * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right (hdk.le.trans hk.1) (sq_nonneg x)
      linarith only [hm]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |σ| * exp (d * x ^ 2) ≤ (B * density (k - 3) k x) * exp (d * x ^ 2) :=
        mul_le_mul_of_nonneg_right hσ (Real.exp_pos _).le
      _ = B * x ^ (k - 3) * exp (-k * x ^ 2 + d * x ^ 2) := by
        dsimp only [density]
        rw [Real.exp_add]
        ring
      _ ≤ B * exp (-d * x ^ 2) := by
        have hBr : B * x ^ (k - 3) ≤ B := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hB
        exact mul_le_mul hBr he (Real.exp_pos _).le hB
  refine ⟨d, Q, rfl, hd, hQ, hq, hsigma, ?_⟩
  have hlim : Tendsto (fun x : ℝ => B * exp (-d * x ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [density, Real.rpow_zero, one_mul, mul_zero] using
      (density_tendsto_zero 0 hd).const_mul B
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro k hk x hx σ hσ
  have hxone : 1 ≤ x := (le_max_left 1 M).trans hx
  exact (hsigma k hk x hxone σ hσ).trans
    (hM x ((le_max_right 1 M).trans hx)).le

end GiantVortex.CouplingEtaGaussianEnvelopes

end
