module

public import GiantVortex.NonlinearLeftPolynomialBounds
public import GiantVortex.GaussianPolynomialMonotonicity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quadratic vanishing of both nonlinear sources gives a Gaussian
margin beyond the original chart weight. -/

public section
namespace GiantVortex.NonlinearLeft

theorem source_quadratic_bound {β G φ h t M B b : ℝ}
    (hβ : |β| ≤ 4) (hB : 0 ≤ B) (hb : 1 ≤ b) (ht : 0 ≤ t)
    (htM : t ≤ M) (hG : |G| ≤ B*b) (hφ : |φ| ≤ t) (hh : |h| ≤ t) :
    |scalarSource β G φ h| ≤ (8*B+30*M)*b*t^2 ∧
      |magneticSource G φ h| ≤ (8*B+30*M)*b*t^2 := by
  have hs := scalarSource_sub_bound (β := β) (G := G) (ψ := 0) (k := 0) hφ hh
    (by simpa only [abs_zero] using ht) (by simpa only [abs_zero] using ht)
  have hm := magneticSource_sub_bound (G := G) (ψ := 0) (k := 0) hφ hh
    (by simpa only [abs_zero] using ht)
  simp only [scalarSource, magneticSource, mul_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, sub_zero] at hs hm
  have hBt : 0 ≤ B*b*t := mul_nonneg (mul_nonneg hB (zero_le_one.trans hb)) ht
  have hscoef : 2 * |G| * t+(3+3 * |β|)*t^2 ≤ 4*B*b*t+15*t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hG ht,
      mul_le_mul_of_nonneg_right hβ (sq_nonneg t), hBt]
  have hmcoef : 4 * |G| * t+6*t^2 ≤ 4*B*b*t+15*t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hG ht, sq_nonneg t]
  have hsum : |φ|+|h| ≤ 2*t := by linarith only [hφ, hh]
  have hM : 0 ≤ M := ht.trans htM
  have htcube : t^3 ≤ M*b*t^2 := by
    have hMb := mul_le_mul_of_nonneg_left hb hM
    have htMb : t ≤ M*b := htM.trans (by simpa only [mul_one] using hMb)
    nlinarith only [mul_le_mul_of_nonneg_right htMb (sq_nonneg t)]
  have hfinish : (4*B*b*t+15*t^2)*(2*t) ≤ (8*B+30*M)*b*t^2 := by
    nlinarith only [htcube]
  refine ⟨hs.trans ((mul_le_mul hscoef hsum (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity)).trans hfinish),
    hm.trans ((mul_le_mul hmcoef hsum (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity)).trans hfinish)⟩

theorem quadratic_gaussian_weight_bound {K c p x : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p+2 ≤ c/2*K^2) (hx : K ≤ x) :
    (1+x)*((1+x)^p*Real.exp (-c*(x^2-K^2)))^2 ≤
      (1+K)^(2*p+1)*Real.exp (-(3*c/2)*(x^2-K^2)) := by
  have hbase : 0 < 1+x := by linarith only [hK,hx]
  have hb := GaussianInterval.polynomial_gaussian_endpoint_le
    (show 0 < c/2 by positivity) hK
    (show 2*p+1 ≤ 2*(c/2)*K^2 by linarith only [hcut]) le_rfl hx
  have he : Real.exp (-(c/2)*(x^2-K^2))*Real.exp (-(3*c/2)*(x^2-K^2)) =
      (Real.exp (-c*(x^2-K^2)))^2 := by
    rw [pow_two (Real.exp (-c*(x^2-K^2))),← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hp : (1+x)^(2*p+1) = (1+x)*(1+x)^p*(1+x)^p := by
    rw [show 2*p+1 = p+p+1 by ring,Real.rpow_add hbase,Real.rpow_add hbase,
      Real.rpow_one]
    ring
  calc
    _ = ((1+x)^(2*p+1)*Real.exp (-(c/2)*(x^2-K^2)))*
        Real.exp (-(3*c/2)*(x^2-K^2)) := by rw [hp,mul_assoc _ (Real.exp _) _,he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

theorem nonlinear_gaussian_source_bounds {K c p r B β G φ h x : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p+2 ≤ c/2*K^2)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hβ : |β| ≤ 4) (hx : K ≤ x)
    (hG : |G| ≤ B*(1+x))
    (hφ : |φ| ≤ r*((1+x)^p*Real.exp (-c*(x^2-K^2))))
    (hh : |h| ≤ r*((1+x)^p*Real.exp (-c*(x^2-K^2)))) :
    |scalarSource β G φ h| ≤
        ((8*B+30*(r*(1+K)^p))*r^2*(1+K)^(2*p+1))*
          Real.exp (-(3*c/2)*(x^2-K^2)) ∧
      |magneticSource G φ h| ≤
        ((8*B+30*(r*(1+K)^p))*r^2*(1+K)^(2*p+1))*
          Real.exp (-(3*c/2)*(x^2-K^2)) := by
  let w : ℝ := (1+x)^p*Real.exp (-c*(x^2-K^2))
  have hb : 0 < 1+x := by linarith only [hK,hx]
  have hbk : 0 < 1+K := by linarith only [hK]
  have hw : 0 ≤ w := mul_nonneg (Real.rpow_nonneg hb.le p) (Real.exp_pos _).le
  have hweight : w ≤ (1+K)^p := GaussianInterval.polynomial_gaussian_endpoint_le
    hc hK (by nlinarith only [hcut,mul_pos hc (sq_pos_of_pos (zero_lt_one.trans_le hK))])
    le_rfl hx
  have hs := source_quadratic_bound hβ hB
    (show 1 ≤ 1+x by linarith only [hK,hx]) (mul_nonneg hr hw)
    (mul_le_mul_of_nonneg_left hweight hr) hG hφ hh
  have hco : 0 ≤ 8*B+30*(r*(1+K)^p) := by positivity
  have htail := mul_le_mul_of_nonneg_left (quadratic_gaussian_weight_bound hK hc hcut hx)
    (mul_nonneg hco (sq_nonneg r))
  have hfinish : (8*B+30*(r*(1+K)^p))*(1+x)*(r*w)^2 ≤
      ((8*B+30*(r*(1+K)^p))*r^2*(1+K)^(2*p+1))*
        Real.exp (-(3*c/2)*(x^2-K^2)) := by
    convert htail using 1
    · dsimp only [w]
      ring
    · ring
  exact ⟨hs.1.trans hfinish,hs.2.trans hfinish⟩

end GiantVortex.NonlinearLeft
end
