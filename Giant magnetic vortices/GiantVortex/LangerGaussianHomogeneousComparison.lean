module

public import GiantVortex.LangerHomogeneousDifference
public import GiantVortex.GaussianComparisonWeightAbsorption
public import GiantVortex.RadiusSquareRootMultiplier
public import GiantVortex.IntervalJetDerivativeIdentification
public import GiantVortex.IntervalWeightedNormAlgebra
public import GiantVortex.GaussianIntervalWeight

/-! The regular/model full-jet comparison survives the physical Langer
factor, and its cubic polynomial loss is absorbed in the original common
Gaussian rate. -/

public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem langer_gaussian_homogeneous_comparison {K T R c p A B : ℝ}
    {f fp g gp : ℝ → ℝ} (hK : 1 ≤ K) (hKT : K < T) (hR : 0 < R) (hTR : 2*T ≤ R)
    (hc : 0 < c) (hp : 0 ≤ p) (hcut : p+2 ≤ c/2*K^2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x ∈ Icc K T, HasDerivWithinAt f (fp x) (Icc K T) x)
    (hg : ∀ x ∈ Icc K T, HasDerivWithinAt g (gp x) (Icc K T) x)
    (hfb : ∀ x ∈ Icc K T, |f x| ≤ Real.exp (-(4*c)*(x^2-K^2)))
    (hgb : ∀ x ∈ Icc K T, |g x| ≤ Real.exp (-(4*c)*(x^2-K^2)))
    (hgp : ∀ x ∈ Icc K T, |gp x| ≤ B*(1+x)*Real.exp (-(4*c)*(x^2-K^2)))
    (hcomp : ∀ x ∈ Icc K T, |f x-g x|+(1+x)⁻¹*|fp x-gp x| ≤
      A/R*(1+x)^3*Real.exp (-(4*c)*(x^2-K^2)))
    (v vm : Jet K T)
    (hv : ∀ x : Icc K T, value v x = Real.sqrt (R-K)/Real.sqrt (R-x)*f x)
    (hvm : ∀ x : Icc K T, value vm x = g x) :
    IntervalGaussian.jetNorm (by linarith only [hK] : -1 < K) c (p+2) (v-vm) ≤
      (2*(2*A+2*B+4)*(1+K))/R := by
  let Q : ℝ → ℝ := fun x => (Real.sqrt (R-x))⁻¹*Real.sqrt (R-K)
  let Qp : ℝ → ℝ := fun x => ((Real.sqrt (R-x))⁻¹/(2*(R-x)))*Real.sqrt (R-K)
  have hQ : ∀ x, Q x = Real.sqrt (R-K)/Real.sqrt (R-x) := by intro x; dsimp only [Q]; ring
  have hxd : ∀ x ∈ Icc K T, x < R := by
    intro x hx
    linarith only [hx.2,hTR,hR]
  have hQd : ∀ x ∈ Icc K T, HasDerivAt Q (Qp x) x := fun x hx =>
    (RadiusSquareRootMultiplier.inverse_sqrt_hasDerivAt (hxd x hx)).mul_const (Real.sqrt (R-K))
  have hvel : ∀ x : Icc K T, velocity v x = Qp x*f x+Q x*fp x :=
    velocity_eq_of_value hKT v
      (fun x => (hv x).trans (congrArg (fun a => a*f x) (hQ x).symm))
      (fun x hx => (hQd x hx).hasDerivWithinAt.mul (hf x hx))
  have hvelm := velocity_eq_of_value hKT vm hvm hg
  have hpoint : ∀ x : Icc K T,
      |value (v-vm) x| ≤ ((2*A+2*B+4)*(1+K)/R)*
        IntervalGaussian.weight (by linarith only [hK] : -1 < K) c (p+2) x ∧
      |velocity (v-vm) x| ≤ ((2*A+2*B+4)*(1+K)/R)*
        IntervalGaussian.derivativeWeight (by linarith only [hK] : -1 < K) c (p+2) x := by
    intro x
    have hx0 : 0 ≤ (x:ℝ) := (zero_le_one.trans hK).trans x.property.1
    have hbase : 0 < 1+(x:ℝ) := by linarith only [hx0]
    have hxR : 2*(x:ℝ) ≤ R := by linarith only [x.property.2,hTR]
    have hKR : 2*K ≤ R := by linarith only [hKT,hTR]
    have hqb := RadiusSquareRootMultiplier.sqrt_ratio_bounds hR hx0
      (zero_le_one.trans hK) hxR hKR
    have hqabs : |Q x| ≤ 2 := by rw [hQ x,abs_of_nonneg hqb.1]; exact hqb.2.1
    have hqdiff : |Q x-1| ≤ 2*(1+(x:ℝ))/R := by
      rw [hQ x]
      apply hqb.2.2.trans
      rw [abs_of_nonneg (sub_nonneg.mpr x.property.1)]
      exact div_le_div_of_nonneg_right
        (by linarith only [hK] : 2*((x:ℝ)-K) ≤ 2*(1+(x:ℝ))) hR.le
    have hqprime : |Qp x| ≤ 2/R := RadiusSquareRootMultiplier.derivative_factor_bound
      hR hx0 (zero_le_one.trans hK) hxR hKR
    have hvdiff : |f x-g x| ≤ A/R*(1+(x:ℝ))^3*Real.exp (-(4*c)*((x:ℝ)^2-K^2)) :=
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hbase.le) (abs_nonneg _))).trans
        (hcomp x x.property)
    have hjdiff : |fp x-gp x| ≤ A/R*(1+(x:ℝ))^4*Real.exp (-(4*c)*((x:ℝ)^2-K^2)) := by
      have hh : |fp x-gp x|/(1+(x:ℝ)) ≤
          A/R*(1+(x:ℝ))^3*Real.exp (-(4*c)*((x:ℝ)^2-K^2)) := by
        simpa only [div_eq_mul_inv,mul_comm] using
          (le_add_of_nonneg_left (abs_nonneg (f x-g x))).trans (hcomp x x.property)
      exact ((div_le_iff₀ hbase).mp hh).trans_eq (by ring)
    have he := langer_homogeneous_difference_bound
      (by linarith only [hx0] : 1 ≤ 1+(x:ℝ)) (Real.exp_pos _).le hA hB hR
      hqabs hqdiff hqprime (hfb x x.property) (hgb x x.property) (hgp x x.property) hvdiff hjdiff
    have hw := cubic_fast_gaussian_le_comparison_weight hK hc hp hcut x.property.1
    have hcoef : 0 ≤ (2*A+2*B+4)/R := by positivity
    constructor
    · change |value v x-value vm x| ≤ _
      rw [hv x,hvm x,← hQ x]
      change |Q x*f x-g x| ≤ ((2*A+2*B+4)*(1+K)/R)*
        ((1+(x:ℝ))^(p+2)*Real.exp (-c*((x:ℝ)^2-K^2)))
      apply he.1.trans
      convert mul_le_mul_of_nonneg_left hw hcoef using 1 <;> ring
    · change |velocity v x-velocity vm x| ≤ _
      rw [hvel x,hvelm x]
      change |Qp x*f x+Q x*fp x-gp x| ≤ ((2*A+2*B+4)*(1+K)/R)*
        ((1+(x:ℝ))*((1+(x:ℝ))^(p+2)*Real.exp (-c*((x:ℝ)^2-K^2))))
      have hh := mul_le_mul_of_nonneg_left hw (mul_nonneg hcoef hbase.le)
      apply he.2.trans
      convert hh using 1 <;> ring
  have hn := jetNorm_le _ _ (IntervalGaussian.weight_pos (by linarith only [hK]) c (p+2))
    (IntervalGaussian.derivativeWeight_pos (by linarith only [hK]) c (p+2)) (v-vm)
    (by positivity : 0 ≤ (2*A+2*B+4)*(1+K)/R) (by positivity)
    (fun x => (hpoint x).1) (fun x => (hpoint x).2)
  exact hn.trans_eq (by ring)

end GiantVortex.NonlinearLeft
end
