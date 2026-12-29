module

public import GiantVortex.LocalH1Primitive
public import GiantVortex.RadialAbsoluteValueVariation

/-! Ordinary raw-representative transfer. Equality is almost everywhere on
the positive ray only. Endpoint values of a raw Sobolev function are never
identified pointwise with the continuous representative in these results.
-/

public section
open scoped ContDiff

open Set Function MeasureTheory Filter

namespace GiantVortex.RadialFirstVariationOrdinary

theorem local_ac_weak_test_positive {v ψ : ℝ → ℝ}
    (hv : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval v a b)
    (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
    (hsupport : tsupport ψ ⊆ Ioi 0) :
    (∫ x : ℝ, v x * deriv ψ x) = -(∫ x : ℝ, deriv v x * ψ x) := by
  obtain ⟨a, b, ha, ha1, h1b, hab, hs⟩ :=
    GiantVortex.RadialH1Ordinary.positive_interval_containing_test hcompact hsupport
  have hψa : ψ a = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact (lt_irrefl a) (hs hx).1
  have hψb : ψ b = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact (lt_irrefl b) (hs hx).2
  have hlocal := ac_test_identity (hv a b ha hab)
    (GiantVortex.RadialH1Ordinary.contDiff_absolutelyContinuous_interval hψ a b) hψa hψb
  have hsleft : support (fun x : ℝ => v x * deriv ψ x) ⊆ Ioc a b := by
    intro x hx
    have hdnonzero : deriv ψ x ≠ 0 := fun hzero => hx (by simp only [hzero, mul_zero])
    have hxψ : x ∈ tsupport ψ := support_deriv_subset hdnonzero
    exact ⟨(hs hxψ).1, (hs hxψ).2.le⟩
  have hsright : support (fun x : ℝ => deriv v x * ψ x) ⊆ Ioc a b := by
    intro x hx
    have hψnonzero : ψ x ≠ 0 := fun hzero => hx (by simp only [hzero, mul_zero])
    have hxψ : x ∈ tsupport ψ := subset_tsupport ψ hψnonzero
    exact ⟨(hs hxψ).1, (hs hxψ).2.le⟩
  rwa [intervalIntegral.integral_eq_integral_of_support_subset hsleft,
    intervalIntegral.integral_eq_integral_of_support_subset hsright] at hlocal

theorem positive_test_integral_congr_ae {u v χ : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioi 0)] v)
    (hsupport : tsupport χ ⊆ Ioi 0) :
    (∫ x : ℝ, u x * χ x) = ∫ x : ℝ, v x * χ x := by
  apply integral_congr_ae
  have hglobal := (ae_restrict_iff' measurableSet_Ioi).1 huv
  filter_upwards [hglobal] with x hx
  by_cases hxpos : x ∈ Ioi (0 : ℝ)
  · rw [hx hxpos]
  · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs => hxpos (hsupport hs))
    rw [hzero, mul_zero, mul_zero]

theorem local_ac_representative_raw_weak_identity {u v ψ : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioi 0)] v)
    (hv : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval v a b)
    (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
    (hsupport : tsupport ψ ⊆ Ioi 0) :
    (∫ x : ℝ, u x * deriv ψ x) = -(∫ x : ℝ, deriv v x * ψ x) := by
  calc
    (∫ x : ℝ, u x * deriv ψ x) = ∫ x : ℝ, v x * deriv ψ x :=
      positive_test_integral_congr_ae huv (tsupport_deriv_subset.trans hsupport)
    _ = -(∫ x : ℝ, deriv v x * ψ x) :=
      local_ac_weak_test_positive hv hψ hcompact hsupport

end GiantVortex.RadialFirstVariationOrdinary

end
