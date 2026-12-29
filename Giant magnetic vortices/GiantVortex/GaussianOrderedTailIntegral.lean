module

public import GiantVortex.RadialGaussianTailBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Ordered nonlinear tails in the original Gaussian value weight. The
remaining Gaussian moment is taken on a fixed ray, independently of the
truncation endpoint and observation point. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft

theorem ordered_tail_exponential_bound {K c q x T s : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q)
    (hx : K ≤ x) (hxT : x ≤ T) (hTs : T ≤ s) :
    Real.exp (-(3*c/2)*s^2) ≤
      Real.exp (-(c/4)*T^2)*Real.exp (-(c/4)*s^2)*
        ((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
  have hx0 : 0 ≤ x := (zero_le_one.trans hK).trans hx
  have hT0 : 0 ≤ T := hx0.trans hxT
  have hs0 : 0 ≤ s := hT0.trans hTs
  have hxsq := pow_le_pow_left₀ hx0 (hxT.trans hTs) 2
  have hTsq := pow_le_pow_left₀ hT0 hTs 2
  have hp : 1 ≤ (1+x)^q := Real.one_le_rpow (by linarith only [hx0]) hq
  have he : Real.exp (-(3*c/2)*s^2) ≤
      Real.exp (-(c/4)*T^2)*Real.exp (-(c/4)*s^2)*Real.exp (-c*(x^2-K^2)) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hxsq hc.le,
      mul_le_mul_of_nonneg_left hTsq hc.le,mul_nonneg hc.le (sq_nonneg K)]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (Real.exp_pos (-c*(x^2-K^2))).le

theorem ordered_gaussian_integral_bound {K c q x T A : ℝ} {f : ℝ → ℝ}
    (j : ℕ) (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hx : K ≤ x) (hxT : x ≤ T)
    (hm : AEStronglyMeasurable f (volume.restrict (Ici T)))
    (hf : ∀ s ∈ Ici T, |f s| ≤ A*s^j*Real.exp (-(3*c/2)*s^2)) :
    IntegrableOn f (Ici T) ∧
      |∫ s in Ici T, f s| ≤
        (A*∫ s in Ici (1:ℝ), s^j*Real.exp (-(c/4)*s^2))*
          Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
  let w := (1+x)^q*Real.exp (-c*(x^2-K^2))
  let H := A*Real.exp (-(c/4)*T^2)*w
  have hx0 : 0 ≤ x := (zero_le_one.trans hK).trans hx
  have hT : 1 ≤ T := (hK.trans hx).trans hxT
  have hw : 0 ≤ w := mul_nonneg (Real.rpow_nonneg (by linarith only [hx0]) q)
    (Real.exp_pos _).le
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) hw
  have hi := (RadialCore.gaussian_moment_integrableOn j (by positivity : 0 < c/4)
    (zero_lt_one.trans_le hT)).const_mul H
  have hp : ∀ s ∈ Ici T, |f s| ≤ H*(s^j*Real.exp (-(c/4)*s^2)) := by
    intro s hs
    have he := mul_le_mul_of_nonneg_left
      (ordered_tail_exponential_bound hK hc hq hx hxT hs)
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans (hT.trans hs)) j))
    exact (hf s hs).trans (he.trans_eq (by dsimp only [H,w]; ring))
  have hfi : IntegrableOn f (Ici T) := hi.mono' hm
    ((ae_restrict_mem measurableSet_Ici).mono (fun s hs => by
      simpa only [Real.norm_eq_abs] using hp s hs))
  have hb := (norm_integral_le_integral_norm f).trans
    (setIntegral_mono_on hfi.norm hi measurableSet_Ici (fun s hs => by
      simpa only [Real.norm_eq_abs] using hp s hs))
  have hsub : (∫ s in Ici T, s^j*Real.exp (-(c/4)*s^2)) ≤
      ∫ s in Ici (1:ℝ), s^j*Real.exp (-(c/4)*s^2) :=
    setIntegral_mono_set (RadialCore.gaussian_moment_integrableOn j
      (by positivity : 0 < c/4) zero_lt_one)
      ((ae_restrict_mem measurableSet_Ici).mono (fun s hs =>
        mul_nonneg (pow_nonneg (zero_le_one.trans hs) j) (Real.exp_pos _).le))
      (Ici_subset_Ici.mpr hT).eventuallySubset
  rw [integral_const_mul,Real.norm_eq_abs] at hb
  refine ⟨hfi,hb.trans ((mul_le_mul_of_nonneg_left hsub hH).trans_eq ?_)⟩
  dsimp only [H,w]
  ring

end GiantVortex.NonlinearLeft
end
