module

public import GiantVortex.ScalarMixedGreenCalculus

/-! Finite Green formulas depend only on the forcing inside the finite
interval. No continuity of a zero extension at its endpoint is asserted. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft

theorem scalar_response_congr_on {K T x : ℝ} {d ell F G : ℝ → ℝ}
    (h : ∀ s ∈ Icc K T, F s = G s) (hx : x ∈ Icc K T) :
    ScalarMixedGreenCalculus.response d ell F K T x =
      ScalarMixedGreenCalculus.response d ell G K T x := by
  have hl : (∫ s in K..x,ell s*F s) = ∫ s in K..x,ell s*G s :=
    intervalIntegral.integral_congr (fun s hs => by
      rw [uIcc_of_le hx.1] at hs
      rw [h s ⟨hs.1,hs.2.trans hx.2⟩])
  have hr : (∫ s in x..T,d s*F s) = ∫ s in x..T,d s*G s :=
    intervalIntegral.integral_congr (fun s hs => by
      rw [uIcc_of_le hx.2] at hs
      rw [h s ⟨hx.1.trans hs.1,hs.2⟩])
  simp only [ScalarMixedGreenCalculus.response,hl,hr]

theorem magnetic_response_congr_on {K T x : ℝ} {F G : ℝ → ℝ}
    (h : ∀ s ∈ Icc K T, F s = G s) (hx : x ∈ Icc K T) :
    (∫ s in x..T,(s-x)*F s) = ∫ s in x..T,(s-x)*G s :=
  intervalIntegral.integral_congr (fun s hs => by
    rw [uIcc_of_le hx.2] at hs
    rw [h s ⟨hx.1.trans hs.1,hs.2⟩])

end GiantVortex.NonlinearLeft
end
