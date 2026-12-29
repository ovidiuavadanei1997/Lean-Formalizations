module

public import GiantVortex.MagneticNonlinearTailEstimate
public import GiantVortex.GreenTruncationIdentities
public import GiantVortex.IntervalGaussianCoordinateNorm
public import GiantVortex.IntervalJetDerivativeIdentification

/-! The magnetic truncation residual in the literal weighted jet norm.
The discarded value tail has a minus sign, while its derivative is the
positive omitted forcing integral. -/

public section
open Set MeasureTheory
namespace GiantVortex.NonlinearLeft

theorem magnetic_truncation_residual_norm {K c q A : ℝ} {F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici K))
    (hFb : ∀ s ∈ Ici K, |F s| ≤ A*Real.exp (-(3*c/2)*s^2)) :
    let M0 := ∫ s in Ici (1:ℝ), Real.exp (-(c/4)*s^2)
    let M1 := ∫ s in Ici (1:ℝ), s*Real.exp (-(c/4)*s^2)
    let H := A*(M0+M1)
    0 ≤ H ∧ ∀ T : ℝ, ∀ hKT : K < T, ∀ z : IntervalC1.Jet K T,
      (∀ x : Icc K T, IntervalC1.value z x =
        (∫ s in (x:ℝ)..T,(s-x)*F s)-(∫ s in Ici (x:ℝ),(s-x)*F s)) →
      IntervalGaussian.jetNorm (by linarith only [hK] : -1 < K) c q z ≤
        (2*H)*Real.exp (-(c/4)*T^2) := by
  intro M0 M1 H
  have hb := magnetic_nonlinear_tail_bounds hK hc hq hA hF hFb
  refine ⟨hb.1,?_⟩
  intro T hKT z hz
  have hi := hb.2.1.mono_set (Ici_subset_Ici.mpr hKT.le)
  have hi1 := hb.2.2.1.mono_set (Ici_subset_Ici.mpr hKT.le)
  have hv : ∀ x : Icc K T, IntervalC1.value z x = -(∫ s in Ici T,(s-x)*F s) :=
    fun x => (hz x).trans (magnetic_green_truncation_identity hb.2.1 hb.2.2.1
      x.property.1 x.property.2).1
  have hm : ∀ x : ℝ, (∫ s in Ici T,(s-x)*F s) =
      (∫ s in Ici T,s*F s)-x*(∫ s in Ici T,F s) := by
    intro x
    simp only [sub_mul,integral_sub hi1 (hi.const_mul x),integral_const_mul]
  have hv' : ∀ x : Icc K T, IntervalC1.value z x =
      (x:ℝ)*(∫ s in Ici T,F s)-(∫ s in Ici T,s*F s) := by
    intro x
    rw [hv x,hm]
    ring
  have hj : ∀ x : Icc K T, IntervalC1.velocity z x = ∫ s in Ici T,F s :=
    IntervalC1.velocity_eq_of_value hKT z hv' (fun x _ => by
      simpa only [one_mul] using
        ((hasDerivWithinAt_id x (Icc K T)).mul_const (∫ s in Ici T,F s)).sub_const
          (∫ s in Ici T,s*F s))
  have hn := IntervalGaussian.jetNorm_le_twice_of_coordinate_bound (zero_le_one.trans hK)
    (mul_nonneg hb.1 (Real.exp_pos _).le) z
    (fun x => by
      rw [hv x,abs_neg]
      exact (hb.2.2.2 T x x.property.1 x.property.2).1)
    (fun x => (congrArg abs (hj x)).trans_le (hb.2.2.2 T x x.property.1 x.property.2).2)
  exact hn.trans_eq (by ring)

end GiantVortex.NonlinearLeft
end
