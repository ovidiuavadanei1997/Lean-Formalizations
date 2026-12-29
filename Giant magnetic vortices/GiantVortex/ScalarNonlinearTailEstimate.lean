module

public import GiantVortex.ScalarHalfLineOrderedKernel
public import GiantVortex.GaussianOrderedTailIntegral

/-! The omitted scalar nonlinear tail, uniformly in the truncation endpoint,
controls both the value and its physical derivative. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

theorem scalar_nonlinear_tail_bounds {K c q B A : ℝ} {d dp F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hd : ContinuousOn d (Ici K)) (hpos : ∀ s ∈ Ici K, 0 < d s)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici K, x ≤ s →
      d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x)
    (hF : ContinuousOn F (Ici K))
    (hFb : ∀ s ∈ Ici K, |F s| ≤ A*Real.exp (-(3*c/2)*s^2)) :
    let H := (1/(4*c)+(B/(4*c)+1))*A*
      (∫ s in Ici (1:ℝ), Real.exp (-(c/4)*s^2))
    0 ≤ H ∧ ∀ T x : ℝ, K ≤ x → x ≤ T →
      |companion d K x*(∫ s in Ici T,d s*F s)| ≤
        H*Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) ∧
      |companionJet d dp K x*(∫ s in Ici T,d s*F s)| ≤
        H*Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
  intro H
  let L := 1/(4*c)+(B/(4*c)+1)
  let M := ∫ s in Ici (1:ℝ), Real.exp (-(c/4)*s^2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hM : 0 ≤ M := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨mul_nonneg (mul_nonneg hL hA) hM,?_⟩
  intro T x hx hxT
  have hb : ∀ k : ℝ, (∀ s ∈ Ici T, |k*d s| ≤ L) →
      |k*(∫ s in Ici T,d s*F s)| ≤
        (L*A*M)*Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
    intro k hk
    have hmeas : AEStronglyMeasurable (fun s => k*d s*F s) (volume.restrict (Ici T)) :=
      (((hd.mono (Ici_subset_Ici.mpr (hx.trans hxT))).const_mul k).mul
      (hF.mono (Ici_subset_Ici.mpr (hx.trans hxT)))).aestronglyMeasurable measurableSet_Ici
    have hh := ordered_gaussian_integral_bound (f := fun s => k*d s*F s) 0
      hK hc hq (mul_nonneg hL hA) hx hxT hmeas (fun s hs => by
        simpa only [pow_zero,mul_one,mul_assoc] using
          (abs_mul (k*d s) (F s)).trans_le
            (mul_le_mul (hk s hs) (hFb s ((hx.trans hxT).trans hs)) (abs_nonneg _) hL))
    have hid : (∫ s in Ici T,k*d s*F s) = k*(∫ s in Ici T,d s*F s) := by
      simp only [mul_assoc,integral_const_mul]
    simpa only [pow_zero,one_mul,hid,M] using hh.2
  exact ⟨hb (companion d K x) (fun s hs =>
    (halfLine_ordered_kernel_bounds hK (by positivity : 0 < 4*c) hB hd hpos hratio hjet
      hx (hxT.trans hs)).1),
    hb (companionJet d dp K x) (fun s hs =>
    (halfLine_ordered_kernel_bounds hK (by positivity : 0 < 4*c) hB hd hpos hratio hjet
      hx (hxT.trans hs)).2)⟩

theorem scalar_source_product_integrable {K c A : ℝ} {d F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hA : 0 ≤ A)
    (hd : ContinuousOn d (Ici K)) (hpos : ∀ s ∈ Ici K, 0 < d s)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici K, x ≤ s →
      d s/d x ≤ Real.exp (-(4*c)*(s^2-x^2)))
    (hF : ContinuousOn F (Ici K))
    (hFb : ∀ s ∈ Ici K, |F s| ≤ A*Real.exp (-(3*c/2)*s^2)) :
    IntegrableOn (fun s => d s*F s) (Ici K) := by
  apply (ordered_gaussian_integral_bound (f := fun s => d s*F s) 0 hK hc
    (q := 0) le_rfl (mul_nonneg (hpos K le_rfl).le hA) le_rfl le_rfl
    ((hd.mul hF).aestronglyMeasurable measurableSet_Ici) ?_).1
  intro s hs
  rw [abs_mul,pow_zero,mul_one]
  exact (mul_le_mul
    (frame_le_left_of_gaussian_ratio (zero_le_one.trans hK) (by positivity : 0 ≤ 4*c)
      hpos hratio hs) (hFb s hs) (abs_nonneg _) (hpos K le_rfl).le).trans_eq (by ring)

end GiantVortex.NonlinearLeft
end
