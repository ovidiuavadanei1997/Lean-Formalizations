module

public import GiantVortex.Frozen.PreliminaryRadiusLocalizationV1
public import GiantVortex.RadialUniformRadiusEventually
public import GiantVortex.EmptyCoreAffineDefectBounds

/-! Sharp localization gives the actual affine-background defect, uniformly
over compact couplings and every radial minimizer. The same constant also
controls the physical derivative needed for the trace comparison. -/

public section
open Set Filter
namespace GiantVortex.NonlinearLeft

theorem exists_actual_affine_background_bounds (J : Set (Ioo (0:ℝ) 4))
    (hJ : IsCompact J) (hJo : OrdConnected J) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0:ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
      let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
      0 < R ∧ (n:ℝ)/R^2 ≤ 2 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ R/2 →
        |(n:ℝ)/(R-x)-n*(R-x)/R^2-Real.sqrt (β:ℝ)*x| ≤ A/R*(1+x)^2 ∧
        |(n:ℝ)/(R-x)^2+n/R^2-Real.sqrt (β:ℝ)| ≤ A/R*(1+x) := by
  obtain ⟨A,hA,N₀,hN₀,hsharp⟩ := preliminary_radius_localization J hJ hJo
  obtain ⟨Nr,hNr,hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (eventually_ge_atTop (max 2 A))
  refine ⟨A+16,by positivity,max N₀ Nr,hN₀.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R
  have hrad : max 2 A ≤ R := hr β hβ n ((le_max_right _ _).trans hn) U hU hmin
  have hR : 0 < R := (by norm_num : (0:ℝ) < 2).trans_le ((le_max_left _ _).trans hrad)
  have hAR : A/R ≤ 1 := (div_le_one hR).mpr ((le_max_right _ _).trans hrad)
  have hν : Real.sqrt (β:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by simpa only [show (2:ℝ)^2=4 by norm_num] using β.property.2.le⟩
  have hs := (hsharp β hβ n ((le_max_left _ _).trans hn) U hU hmin).2
  have hs' : 2*((n:ℝ)/R^2)-Real.sqrt (β:ℝ) ≤ A/R := by
    simpa only [mul_div_assoc] using (le_abs_self _).trans hs
  have hq : (n:ℝ)/R^2 ≤ 2 := by linarith only [hs',hν,hAR]
  refine ⟨hR,hq,?_⟩
  intro x hx hxR
  have hv := EmptyCore.gauge_affine_defect_bound (Nat.cast_nonneg n) hR hx hxR hq hs
  have hj := EmptyCore.gauge_jet_affine_defect_bound (Nat.cast_nonneg n) hR hx hxR hq hs
  constructor
  · apply hv.trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hR.le
    nlinarith only [mul_nonneg hA.le hx,mul_nonneg hA.le (sq_nonneg x),sq_nonneg x,hA.le,hx]
  · apply hj.trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hR.le
    nlinarith only [mul_nonneg hA.le hx]

end GiantVortex.NonlinearLeft
end
