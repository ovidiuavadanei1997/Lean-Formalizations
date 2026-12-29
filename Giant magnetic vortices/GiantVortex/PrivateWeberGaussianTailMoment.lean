module

public import GiantVortex.PrivateGaussianMomentsBounds
public import GiantVortex.PrivateWeberTailIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual Gaussian second inverse-power tail at the literal Weber scale.
The one-sided flux estimate does not require an absolute-value cutoff on
nu-4. Its integral identity is the existing genuine Gaussian FTC theorem.
Unelaborated ordinary proof proposal; no physical mode is defined. -/

public section

open Set Real MeasureTheory

namespace GiantVortex.PrivateWeberGaussianTailMoment

open PrivateGaussianMoments PrivateWeberModelKernel PrivateWeberTailIntegrability

theorem gaussian_flux_one_sided {ν x s : ℝ}
    (hx : 0 < x) (hcut : 2 * ν ≤ x ^ 2) (hs : x ≤ s) :
    (1 / 2 : ℝ) * density (ν - 3) (1 / 2) s ≤
      density (ν - 3) (1 / 2) s - (ν - 4) * density (ν - 5) (1 / 2) s := by
  have hspos : 0 < s := hx.trans_le hs
  have hsq : x ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hx.le hspos.le).2 hs
  have hcoeff : (ν - 4) / s ^ 2 ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hspos)).2
    linarith only [hcut, hsq]
  have hρ := (density_pos (ν - 3) (1 / 2) hspos).le
  have hshift := density_sub_two (ν - 3) (1 / 2) hspos
  rw [show ν - 3 - 2 = ν - 5 by ring] at hshift
  rw [hshift]
  have hmul := mul_le_mul_of_nonneg_right hcoeff hρ
  simp only [div_eq_mul_inv] at hmul ⊢
  nlinarith only [hmul]

theorem gaussian_zeroth_one_sided {ν x : ℝ}
    (hx : 0 < x) (hcut : 2 * ν ≤ x ^ 2) :
    zeroth (ν - 3) (1 / 2) x ≤ 2 * density (ν - 4) (1 / 2) x := by
  have h0 := density_integrableOn (ν - 3) (b := (1 / 2 : ℝ)) (by norm_num) hx
  have h2 := density_integrableOn (ν - 5) (b := (1 / 2 : ℝ)) (by norm_num) hx
  have hi := integral_mono_ae (h0.const_mul (1 / 2 : ℝ))
    (h0.sub (h2.const_mul (ν - 4))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact gaussian_flux_one_sided hx hcut hs)
  change (∫ s in Ici x, (1 / 2 : ℝ) * density (ν - 3) (1 / 2) s) ≤
    ∫ s in Ici x, density (ν - 3) (1 / 2) s -
      (ν - 4) * density (ν - 5) (1 / 2) s at hi
  rw [integral_const_mul] at hi
  have hflux := flux_integral (ν - 3) (b := (1 / 2 : ℝ)) (by norm_num) hx
  simp only [show ν - 3 - 1 = ν - 4 by ring,
    show ν - 3 - 2 = ν - 5 by ring, show 2 * (1 / 2 : ℝ) = 1 by norm_num,
    one_mul] at hflux
  rw [hflux] at hi
  change (1 / 2 : ℝ) * zeroth (ν - 3) (1 / 2) x ≤ _ at hi
  linarith only [hi]

theorem model_gaussian_inverse_square_tail {ν x : ℝ}
    (hx : 0 < x) (hcut : 2 * ν ≤ x ^ 2) :
    IntegrableOn (fun s : ℝ => weight ν (-s) ^ 2 / s ^ 2) (Ici x) ∧
    (∫ s in Ici x, weight ν (-s) ^ 2 / s ^ 2) ≤
      2 * weight ν (-x) ^ 2 / x ^ 3 := by
  have heq : ∀ s ∈ Ici x, weight ν (-s) ^ 2 / s ^ 2 =
      density (ν - 3) (1 / 2) s := by
    intro s hs
    simpa only [Nat.cast_ofNat, show ν - 1 - (2 : ℝ) = ν - 3 by ring] using
      reflected_weight_square_div_pow ν 2 (hx.trans_le hs)
  have hint := (density_integrableOn (ν - 3) (b := (1 / 2 : ℝ))
    (by norm_num) hx).congr_fun (fun s hs => (heq s hs).symm) measurableSet_Ici
  refine ⟨hint, ?_⟩
  have hbound := gaussian_zeroth_one_sided hx hcut
  have h3 := reflected_weight_square_div_pow ν 3 hx
  simp only [Nat.cast_ofNat] at h3
  rw [show ν - 1 - (3 : ℝ) = ν - 4 by ring] at h3
  rw [setIntegral_congr_fun measurableSet_Ici heq]
  change zeroth (ν - 3) (1 / 2) x ≤ _
  rw [show 2 * weight ν (-x) ^ 2 / x ^ 3 =
    2 * (weight ν (-x) ^ 2 / x ^ 3) by ring, h3]
  exact hbound

end GiantVortex.PrivateWeberGaussianTailMoment

end
