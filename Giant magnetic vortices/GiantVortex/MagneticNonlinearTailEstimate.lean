module

public import GiantVortex.GaussianOrderedTailIntegral

/-! The omitted magnetic Green value and velocity tails have a common
Gaussian estimate. Its constant is independent of the forcing within the
fixed envelope and of the truncation endpoint. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft

theorem magnetic_nonlinear_tail_bounds {K c q A : ℝ} {F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici K))
    (hFb : ∀ s ∈ Ici K, |F s| ≤ A*Real.exp (-(3*c/2)*s^2)) :
    let M0 := ∫ s in Ici (1:ℝ), Real.exp (-(c/4)*s^2)
    let M1 := ∫ s in Ici (1:ℝ), s*Real.exp (-(c/4)*s^2)
    let H := A*(M0+M1)
    0 ≤ H ∧ IntegrableOn F (Ici K) ∧
      IntegrableOn (fun s => s*F s) (Ici K) ∧
      ∀ T x : ℝ, K ≤ x → x ≤ T →
        |∫ s in Ici T,(s-x)*F s| ≤
          H*Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) ∧
        |∫ s in Ici T,F s| ≤
          H*Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
  intro M0 M1 H
  have hM0 : 0 ≤ M0 := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hM1 : 0 ≤ M1 := setIntegral_nonneg measurableSet_Ici
    (fun s hs => mul_nonneg (zero_le_one.trans hs) (Real.exp_pos _).le)
  have h0 : ∀ T x : ℝ, K ≤ x → x ≤ T →
      IntegrableOn F (Ici T) ∧
        |∫ s in Ici T,F s| ≤
          (A*M0)*Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by
    intro T x hx hxT
    simpa only [pow_zero,mul_one,one_mul,M0] using
      ordered_gaussian_integral_bound 0 hK hc hq hA hx hxT
        ((hF.mono (Ici_subset_Ici.mpr (hx.trans hxT))).aestronglyMeasurable measurableSet_Ici)
        (fun s hs => by simpa only [pow_zero,mul_one] using hFb s ((hx.trans hxT).trans hs))
  have hi1 : IntegrableOn (fun s => s*F s) (Ici K) :=
    (ordered_gaussian_integral_bound (f := fun s => s*F s) 1 hK hc hq hA le_rfl le_rfl
      ((continuousOn_id.mul hF).aestronglyMeasurable measurableSet_Ici)
      (fun s hs => by
        rw [abs_mul,abs_of_nonneg (zero_le_one.trans (hK.trans hs)),pow_one]
        exact (mul_le_mul_of_nonneg_left (hFb s hs)
          (zero_le_one.trans (hK.trans hs))).trans_eq (by ring))).1
  refine ⟨mul_nonneg hA (add_nonneg hM0 hM1),(h0 K K le_rfl le_rfl).1,hi1,?_⟩
  intro T x hx hxT
  have hx0 : 0 ≤ x := (zero_le_one.trans hK).trans hx
  have ht : 0 ≤ Real.exp (-(c/4)*T^2)*((1+x)^q*Real.exp (-c*(x^2-K^2))) := by positivity
  have hval := ordered_gaussian_integral_bound (f := fun s => (s-x)*F s) 1
    hK hc hq hA hx hxT
    (((continuousOn_id.sub continuousOn_const).mul
      (hF.mono (Ici_subset_Ici.mpr (hx.trans hxT)))).aestronglyMeasurable measurableSet_Ici)
    (fun s hs => by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hxT.trans hs)),pow_one]
      calc
        (s-x)*|F s| ≤ s*(A*Real.exp (-(3*c/2)*s^2)) :=
          mul_le_mul (sub_le_self s hx0) (hFb s ((hx.trans hxT).trans hs))
            (abs_nonneg _) (zero_le_one.trans ((hK.trans hx).trans (hxT.trans hs)))
        _ = _ := by ring)
  constructor
  · have hb := hval.2
    simp only [pow_one] at hb
    exact hb.trans (by
      simpa only [M1,H,mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM0) hA) ht)
  · exact (h0 T x hx hxT).2.trans (by
      simpa only [H,mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM1) hA) ht)

end GiantVortex.NonlinearLeft
end
