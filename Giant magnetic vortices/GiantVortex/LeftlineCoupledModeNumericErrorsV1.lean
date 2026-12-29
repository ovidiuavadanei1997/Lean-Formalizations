module

public import GiantVortex.LeftlineCoupledModeCDFBoundsV1
public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform numerical absorption of the actual mode CDF bounds. Constants
precede every frequency, coordinate and mode value; all lower amplitudes
and the literal scalar log-CDF identity remain explicit. -/

public section

open Real Set

namespace GiantVortex.CoupledModeErrorBounds

open PrivateGaussianMoments

private theorem density_div_density (r s b d : ℝ) {x : ℝ} (hx : 0 < x) :
    density r b x / density s d x = density (r - s) (b - d) x := by
  dsimp only [density]
  have he : exp (-(b - d) * x ^ 2) = exp (-b * x ^ 2) / exp (-d * x ^ 2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [Real.rpow_sub hx, he]
  field_simp [(Real.rpow_pos_of_pos hx s).ne', (Real.exp_pos (-d * x ^ 2)).ne']

/-- One positive c=klo/4 and C precede every frequency, reflected coordinate
and actual mode value. The natural CDF bounds and source Gaussian profile
comparisons give the normalized magnetic position and velocity error. -/
theorem exists_common_normalized_magnetic_error_bound {klo L Up Up1 : ℝ}
    (hklo : 0 < klo) (hL : 0 < L) (hUp : 0 ≤ Up) (hUp1 : 0 ≤ Up1) :
    ∃ c C : ℝ, c = klo / 4 ∧ 0 < c ∧ 0 < C ∧
      ∀ k ∈ Icc klo 2, ∀ x : ℝ, 1 ≤ x → ∀ ξ ψ ψp : ℝ,
        L * density ((k - 1) / 2) (k / 2) x ≤ ξ →
        |ψ| ≤ ((4 / 3 : ℝ) * Up) * density (k - 2) k x →
        |ψp| ≤ ((5 / 3 : ℝ) * Up1) * density (k - 1) k x →
        |ψ / ξ| + |ψp / ξ| ≤ C * exp (-c * x ^ 2) := by
  let A1 : ℝ := ((4 / 3 : ℝ) * Up) / L
  let A2 : ℝ := ((5 / 3 : ℝ) * Up1) / L
  have hA1 : 0 ≤ A1 := div_nonneg (mul_nonneg (by norm_num) hUp) hL.le
  have hA2 : 0 ≤ A2 := div_nonneg (mul_nonneg (by norm_num) hUp1) hL.le
  obtain ⟨C, hC, hbound⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound
    1 (show 0 < A1 + A2 + 1 by linarith only [hA1, hA2])
      (show klo / 4 < klo / 2 by linarith only [hklo])
  refine ⟨klo / 4, C, rfl, div_pos hklo (by norm_num), hC, ?_⟩
  intro k hk x hx ξ ψ ψp hlower hψ hψp
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  let a : ℝ := (k - 1) / 2
  have hρ : 0 < density a (k / 2) x := density_pos _ _ hxpos
  have hbase : 0 < L * density a (k / 2) x := mul_pos hL hρ
  have hξpos : 0 < ξ := hbase.trans_le hlower
  have hquot (j coef val : ℝ) (hc : 0 ≤ coef)
      (hv : |val| ≤ coef * density j k x) :
      |val / ξ| ≤ (coef / L) * density (j - a) (k / 2) x := by
    rw [abs_div, abs_of_pos hξpos]
    calc
      |val| / ξ ≤ (coef * density j k x) / ξ := div_le_div_of_nonneg_right hv hξpos.le
      _ ≤ (coef * density j k x) / (L * density a (k / 2) x) :=
        div_le_div_of_nonneg_left (mul_nonneg hc (density_pos _ _ hxpos).le) hbase hlower
      _ = (coef / L) * (density j k x / density a (k / 2) x) := by ring
      _ = _ := by rw [density_div_density j a k (k / 2) hxpos, show k - k / 2 = k / 2 by ring]
  have hpoly (j : ℝ) (hj : j ≤ 1) :
      density j (k / 2) x ≤ x * exp (-(klo / 2) * x ^ 2) := by
    have hr : x ^ j ≤ x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hj
    have he : exp (-(k / 2) * x ^ 2) ≤ exp (-(klo / 2) * x ^ 2) := by
      apply exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hk.1 (sq_nonneg x)
      nlinarith only [hm]
    exact mul_le_mul hr he (exp_pos _).le hxpos.le
  have hp1 := hpoly (k - 2 - a) (by dsimp only [a]; linarith only [hk.2])
  have hp2 := hpoly (k - 1 - a) (by dsimp only [a]; linarith only [hk.2])
  have hsqrt : x ≤ sqrt (1 + x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg x])
  calc
    |ψ / ξ| + |ψp / ξ| ≤
        A1 * density (k - 2 - a) (k / 2) x + A2 * density (k - 1 - a) (k / 2) x :=
      add_le_add (hquot (k - 2) ((4 / 3 : ℝ) * Up) ψ (mul_nonneg (by norm_num) hUp) hψ)
        (hquot (k - 1) ((5 / 3 : ℝ) * Up1) ψp (mul_nonneg (by norm_num) hUp1) hψp)
    _ ≤ A1 * (x * exp (-(klo / 2) * x ^ 2)) + A2 * (x * exp (-(klo / 2) * x ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hp1 hA1) (mul_le_mul_of_nonneg_left hp2 hA2)
    _ ≤ (A1 + A2 + 1) * sqrt (1 + x ^ 2) ^ 1 * exp (-(klo / 2) * x ^ 2) := by
      rw [pow_one]
      have hcoef := mul_le_mul (show A1 + A2 ≤ A1 + A2 + 1 by linarith)
        hsqrt hxpos.le (show 0 ≤ A1 + A2 + 1 by linarith only [hA1, hA2])
      have hm := mul_le_mul_of_nonneg_right hcoef (exp_pos (-(klo / 2) * x ^ 2)).le
      nlinarith only [hm]
    _ ≤ _ := hbound x

theorem exists_common_scalar_cubic_error_bound {klo L B CD : ℝ}
    (hklo : 0 < klo) (hL : 0 < L) (hB : 0 ≤ B) (hCD : 0 ≤ CD) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ Icc klo 2, ∀ x : ℝ, 1 ≤ x →
      ∀ D ξ H base slope : ℝ,
        L * density ((k - 1) / 2) (k / 2) x ≤ D → D ≤ ξ →
        |H| ≤ ((B * (4 / 3 : ℝ)) / (2 * klo)) *
          density (4 * ((k - 1) / 2) - 1) (2 * k) x →
        slope - base = H / (D * ξ) →
        |base - (k * x - ((k - 1) / 2) / x)| ≤ CD / x ^ 3 →
        |slope - (k * x - ((k - 1) / 2) / x)| ≤ C / x ^ 3 := by
  let F : ℝ := (B * (4 / 3 : ℝ)) / (2 * klo)
  let T : ℝ := (L ^ 2)⁻¹ * F
  let K : ℝ := exp klo * (Nat.factorial 3 : ℝ) / klo ^ 3
  have hF : 0 ≤ F := div_nonneg (mul_nonneg hB (by norm_num)) (by linarith only [hklo])
  have hT : 0 ≤ T := mul_nonneg (inv_nonneg.mpr (sq_nonneg L)) hF
  have hK : 0 < K := div_pos (mul_pos (exp_pos _) (by norm_num)) (pow_pos hklo 3)
  refine ⟨CD + T * K + 1, by nlinarith only [hCD, mul_nonneg hT hK.le], ?_⟩
  intro k hk x hx D ξ H base slope hlower hDξ hH hid hbase
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  let a : ℝ := (k - 1) / 2
  have hρ : 0 < density a (k / 2) x := density_pos _ _ hxpos
  have hLρ : 0 < L * density a (k / 2) x := mul_pos hL hρ
  have hD : 0 < D := hLρ.trans_le hlower
  have hξ : 0 < ξ := hD.trans_le hDξ
  have hs : (L * density a (k / 2) x) ^ 2 ≤ D * ξ := by
    have hsq := (sq_le_sq₀ hLρ.le hD.le).2 hlower
    have hm := mul_le_mul_of_nonneg_left hDξ hD.le
    nlinarith only [hsq, hm]
  have hinv : (D * ξ)⁻¹ ≤ ((L * density a (k / 2) x) ^ 2)⁻¹ :=
    (inv_le_inv₀ (mul_pos hD hξ) (sq_pos_of_pos hLρ)).2 hs
  have hcorr : |slope - base| ≤ T * density (k - 2) k x := by
    rw [hid, abs_div, abs_of_pos (mul_pos hD hξ)]
    calc
      |H| / (D * ξ) = (D * ξ)⁻¹ * |H| := by ring
      _ ≤ ((L * density a (k / 2) x) ^ 2)⁻¹ * (F * density (4 * a - 1) (2 * k) x) :=
        mul_le_mul hinv hH (abs_nonneg H) (inv_nonneg.mpr (sq_nonneg _))
      _ = T * ((density a (k / 2) x ^ 2)⁻¹ * density (4 * a - 1) (2 * k) x) := by
        rw [mul_pow, mul_inv_rev]; dsimp only [T]; ring
      _ = T * density (2 * a - 1) k x := by
        rw [LeftlineGaussianForcingPreludeV1.inverse_square_density_product a k hxpos]
      _ = _ := by rw [show 2 * a - 1 = k - 2 by dsimp only [a]; ring]
  have hρbound : density (k - 2) k x ≤ exp (-klo * x ^ 2) := by
    have hr : x ^ (k - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith only [hk.2])
    have he : exp (-k * x ^ 2) ≤ exp (-klo * x ^ 2) :=
      exp_le_exp.mpr (by have hm := mul_le_mul_of_nonneg_right hk.1 (sq_nonneg x); linarith only [hm])
    exact (mul_le_mul hr he (exp_pos _).le (by norm_num)).trans_eq (one_mul _)
  have hxcube : x ^ 3 ≤ sqrt (1 + x ^ 2) ^ 3 :=
    pow_le_pow_left₀ hxpos.le (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg x])) 3
  have hpoly : density (k - 2) k x * x ^ 3 ≤ K := by
    calc
      density (k - 2) k x * x ^ 3 ≤ exp (-klo * x ^ 2) * sqrt (1 + x ^ 2) ^ 3 :=
        mul_le_mul hρbound hxcube (pow_nonneg hxpos.le 3) (exp_pos _).le
      _ = sqrt (1 + x ^ 2) ^ 3 * exp (-klo * x ^ 2) := mul_comm _ _
      _ ≤ K := GaussianPolynomialAbsorption.sqrt_polynomial_mul_gaussian_le 3 hklo x
  have hcorr3 : |slope - base| ≤ (T * K) / x ^ 3 := by
    apply (le_div_iff₀ (pow_pos hxpos 3)).2
    exact ((mul_le_mul_of_nonneg_right hcorr (pow_nonneg hxpos.le 3)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpoly hT))
  calc
    |slope - (k * x - ((k - 1) / 2) / x)| ≤
        |slope - base| + |base - (k * x - ((k - 1) / 2) / x)| := abs_sub_le _ _ _
    _ ≤ (T * K) / x ^ 3 + CD / x ^ 3 := add_le_add hcorr3 hbase
    _ ≤ (CD + T * K + 1) / x ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hxpos.le 3)

end GiantVortex.CoupledModeErrorBounds

end
