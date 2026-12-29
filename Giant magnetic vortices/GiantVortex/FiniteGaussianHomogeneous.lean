module

public import GiantVortex.NormalizedGaussianHomogeneous
public import GiantVortex.IntervalJetConjugation
public import GiantVortex.Frozen.IntervalGaussianJetNormV1
public import GiantVortex.IntervalWeightedNormAlgebra

/-! The normalized finite homogeneous term, including the differentiated
square-root conjugation, in the original Gaussian sum norm. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_finite_homogeneous {K T R c p B : ℝ} {d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hKT : K < T) (hTR : 2*T ≤ R) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ContinuousOn dp (Icc K T))
    (hbound : ∀ x ∈ Icc K T, |d x| ≤ Real.exp (-c*(x^2-K^2)))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B*(1+x)*|d x|) :
    let ha : -1 < K := by linarith only [hK]
    ∃ z : IntervalC1.Jet K T,
      (∀ x : Icc K T, IntervalC1.value z x = Real.sqrt (R-K)/Real.sqrt (R-x)*d x) ∧
      IntervalGaussian.jetNorm ha c p z ≤ (4+2*B)*(1+K)^(-p) := by
  intro ha
  have hR : 2 ≤ R := by linarith only [hK, hKT, hTR]
  have hq : ∀ x ∈ Icc K T, HasDerivAt
      (fun t : ℝ => Real.sqrt (R-K)*(Real.sqrt (R-t))⁻¹)
      (Real.sqrt (R-K)*((Real.sqrt (R-x))⁻¹/(2*(R-x)))) x :=
    fun x hx => (RadiusSquareRootMultiplier.inverse_sqrt_hasDerivAt
      (by linarith only [hx.2, hTR, hR] : x < R)).const_mul _
  have hqbound : ∀ x : Icc K T,
      |Real.sqrt (R-K)*(Real.sqrt (R-x))⁻¹| ≤ 2 ∧
      |Real.sqrt (R-K)*((Real.sqrt (R-x))⁻¹/(2*(R-x)))| ≤ 2 := fun x =>
    ⟨by simpa only [div_eq_mul_inv, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))] using
        (RadiusSquareRootMultiplier.sqrt_ratio_bounds (by linarith only [hR])
          ((zero_le_one.trans hK).trans x.property.1) (zero_le_one.trans hK)
          (by linarith only [x.property.2, hTR]) (by linarith only [hKT, hTR])).2.1,
      (show |Real.sqrt (R-K)*((Real.sqrt (R-x))⁻¹/(2*(R-x)))| ≤ 2/R from
        by simpa only [mul_comm] using (RadiusSquareRootMultiplier.derivative_factor_bound
        (by linarith only [hR]) ((zero_le_one.trans hK).trans x.property.1)
        (zero_le_one.trans hK) (by linarith only [x.property.2, hTR])
        (by linarith only [hKT, hTR]))).trans
          ((div_le_iff₀ (by linarith only [hR] : 0 < R)).mpr (by linarith only [hR]))⟩
  have hprod : ∀ x ∈ Icc K T, HasDerivWithinAt
      (fun t : ℝ => (Real.sqrt (R-K)*(Real.sqrt (R-t))⁻¹)*d t)
      ((Real.sqrt (R-K)*((Real.sqrt (R-x))⁻¹/(2*(R-x))))*d x +
        (Real.sqrt (R-K)*(Real.sqrt (R-x))⁻¹)*dp x) (Icc K T) x :=
    fun x hx => (hq x hx).hasDerivWithinAt.mul (hd x hx)
  have hpc : ContinuousOn (fun x : ℝ =>
      (Real.sqrt (R-K)*((Real.sqrt (R-x))⁻¹/(2*(R-x))))*d x +
        (Real.sqrt (R-K)*(Real.sqrt (R-x))⁻¹)*dp x) (Icc K T) :=
    ((continuousOn_const.mul
      (((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn.inv₀
        (fun x hx => (Real.sqrt_pos.mpr (show 0 < R-x by linarith only [hx.2, hTR, hR])).ne')).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun x hx => (show 0 < 2*(R-x) by linarith only [hx.2, hTR, hR]).ne'))).mul
      (fun x hx => (hd x hx).continuousWithinAt)).add
      ((show ContinuousOn (fun t : ℝ => Real.sqrt (R-K)*(Real.sqrt (R-t))⁻¹) (Icc K T)
        from fun x hx => (hq x hx).continuousAt.continuousWithinAt).mul hdp)
  refine ⟨IntervalC1.ofFunctions _ _ (fun x hx => (hprod x hx).continuousWithinAt) hpc hprod,
    fun _ => (congrArg (fun q : ℝ => q * _) (div_eq_mul_inv _ _)).symm, ?_⟩
  refine (IntervalC1.jetNorm_le _ _ (IntervalGaussian.weight_pos ha c p)
    (IntervalGaussian.derivativeWeight_pos ha c p) _
    (show 0 ≤ 2*(1+K)^(-p) by positivity)
    (show 0 ≤ (2+2*B)*(1+K)^(-p) by positivity) ?_ ?_).trans_eq (by ring)
  · exact fun x => (abs_mul _ _).trans_le ((mul_le_mul (hqbound x).1
      ((hbound x x.property).trans (normalized_weight_dominates_gaussian hK x.property.1 hp))
      (abs_nonneg _) (by norm_num)).trans_eq (by
        change 2*((1+K)^(-p)*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2)))) =
          (2*(1+K)^(-p))*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2)))
        ring))
  · intro x
    have hb : |d x| ≤ (1+K)^(-p)*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2))) :=
      (hbound x x.property).trans (normalized_weight_dominates_gaussian hK x.property.1 hp)
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_mul _ _).trans_le (mul_le_mul (hqbound x).2 hb (abs_nonneg _) (by norm_num)))
      ((abs_mul _ _).trans_le (mul_le_mul (hqbound x).1
        ((hjet x x.property).trans (mul_le_mul_of_nonneg_left hb
          (mul_nonneg hB (by linarith only [hK, x.property.1]))))
        (abs_nonneg _) (by norm_num)))).trans (by
          change 2*((1+K)^(-p)*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2)))) +
            2*(B*(1+(x:ℝ))*((1+K)^(-p)*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2))))) ≤
            ((2+2*B)*(1+K)^(-p))*((1+(x:ℝ))*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2))))
          nlinarith only [mul_nonneg ((zero_le_one.trans hK).trans x.property.1)
            (show 0 ≤ (1+K)^(-p)*((1+(x:ℝ))^p*Real.exp (-c*((x:ℝ)^2-K^2))) from (abs_nonneg _).trans hb)]))

end GiantVortex.NonlinearLeft
end
