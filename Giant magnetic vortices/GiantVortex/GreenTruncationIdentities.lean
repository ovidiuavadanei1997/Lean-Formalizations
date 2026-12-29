module

public import GiantVortex.ScalarHalfLineGreenCalculus

/-! Exact signs of the discarded tails. These identities use the improper
integrals directly and require no discontinuous forcing to be a continuous
map. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft

theorem scalar_green_truncation_identity {K T x : ℝ} {d dp ell ellp F : ℝ → ℝ}
    (hi : IntegrableOn (fun s => d s*F s) (Ici K)) (hx : K ≤ x) (hxT : x ≤ T) :
    ScalarMixedGreenCalculus.response d ell F K T x-ScalarHalfLine.response d ell F K x =
      ell x*(∫ s in Ici T,d s*F s) ∧
    ScalarMixedGreenCalculus.responseJet d dp ell ellp F K T x-
      ScalarHalfLine.responseJet d dp ell ellp F K x = ellp x*(∫ s in Ici T,d s*F s) := by
  have hs := intervalIntegral.integral_Ici_sub_Ici'
    (hi.mono_set (Ici_subset_Ici.mpr hx))
    (hi.mono_set (Ici_subset_Ici.mpr (hx.trans hxT)))
  constructor
  · unfold ScalarMixedGreenCalculus.response ScalarHalfLine.response
    rw [← hs]
    ring
  · unfold ScalarMixedGreenCalculus.responseJet ScalarHalfLine.responseJet
    rw [← hs]
    ring

theorem magnetic_green_truncation_identity {K T x : ℝ} {F : ℝ → ℝ}
    (hi : IntegrableOn F (Ici K)) (hm : IntegrableOn (fun s => s*F s) (Ici K))
    (hx : K ≤ x) (hxT : x ≤ T) :
    (∫ s in x..T,(s-x)*F s)-(∫ s in Ici x,(s-x)*F s) = -(∫ s in Ici T,(s-x)*F s) ∧
    -(∫ s in x..T,F s)-(-(∫ s in Ici x,F s)) = ∫ s in Ici T,F s := by
  have hig := MagneticHalfLine.green_integrable hi hm hx
  have hs := intervalIntegral.integral_Ici_sub_Ici' hig
    (hig.mono_set (Ici_subset_Ici.mpr hxT))
  have hs0 := intervalIntegral.integral_Ici_sub_Ici'
    (hi.mono_set (Ici_subset_Ici.mpr hx))
    (hi.mono_set (Ici_subset_Ici.mpr (hx.trans hxT)))
  constructor
  · rw [← hs]
    ring
  · rw [← hs0]
    ring

end GiantVortex.NonlinearLeft
end
