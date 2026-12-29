module

public import GiantVortex.GaussianPolynomialMonotonicity
public import GiantVortex.IntervalGaussianWeightPositivity

/-! The spare Gaussian decay absorbs the cubic homogeneous comparison loss;
the weaker final rate also removes the two comparison polynomial powers. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem cubic_fast_gaussian_le_comparison_weight {K c p x : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p+2 ≤ c/2*K^2) (hx : K ≤ x) :
    (1+x)^3*Real.exp (-(4*c)*(x^2-K^2)) ≤
      (1+K)*((1+x)^(p+2)*Real.exp (-c*(x^2-K^2))) := by
  have hx0 : 0 ≤ x := (zero_le_one.trans hK).trans hx
  have hb : 0 < 1+x := by linarith only [hx0]
  have hmono := GaussianInterval.polynomial_gaussian_endpoint_le
    (show 0 < 3*c by positivity) hK
    (q := 1) (show 1 ≤ 2*(3*c)*K^2 by nlinarith only [hp,hcut]) le_rfl hx
  simp only [Real.rpow_one] at hmono
  have hpow : (1+x)^2 ≤ (1+x)^(p+2) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only [hp])
  have he : Real.exp (-(3*c)*(x^2-K^2))*Real.exp (-c*(x^2-K^2)) =
      Real.exp (-(4*c)*(x^2-K^2)) := by rw [← Real.exp_add]; congr 1; ring
  have hh := mul_le_mul hmono hpow (sq_nonneg (1+x)) (by linarith only [hK] : 0 ≤ 1+K)
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-c*(x^2-K^2))).le
  calc
    _ = ((1+x)*Real.exp (-(3*c)*(x^2-K^2))*(1+x)^2)*Real.exp (-c*(x^2-K^2)) := by
      rw [← he]
      ring
    _ ≤ _ := hh'.trans_eq (by ring)

theorem comparison_weight_le_slower_original {K c p x : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : 2 ≤ c*K^2) (hx : K ≤ x) :
    (1+x)^(p+2)*Real.exp (-c*(x^2-K^2)) ≤
      (1+K)^2*((1+x)^p*Real.exp (-(c/2)*(x^2-K^2))) := by
  have hb : 0 < 1+x := by linarith only [hK,hx]
  have hh := GaussianInterval.polynomial_gaussian_endpoint_le
    (show 0 < c/2 by positivity) hK (q := 2)
    (by nlinarith only [hcut]) le_rfl hx
  rw [Real.rpow_two,Real.rpow_two] at hh
  have he : Real.exp (-(c/2)*(x^2-K^2))*Real.exp (-(c/2)*(x^2-K^2)) =
      Real.exp (-c*(x^2-K^2)) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = ((1+x)^2*Real.exp (-(c/2)*(x^2-K^2)))*
        ((1+x)^p*Real.exp (-(c/2)*(x^2-K^2))) := by
      rw [Real.rpow_add hb,Real.rpow_two,← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (Real.rpow_nonneg hb.le p) (Real.exp_pos _).le)

end GiantVortex.NonlinearLeft
end
