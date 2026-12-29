module

public import GiantVortex.ScalarMixedInverseCharacterization
public import GiantVortex.IntervalJetDerivativeIdentification
import Mathlib.Tactic.Ring

/-! Nonzero left data and the exact scalar mixed terminal condition. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1
open ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem mixed_response_iff_boundary {K T C : ℝ} (hKT : K < T) {V d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x*d x) (Icc K T) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (h : Jet K T) (hh : ∀ x : Icc K T, value h x = d x)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x)
    (F : C(Icc K T, ℝ)) (z : Jet K T) :
    z = C • h+S F ↔
    (value z ⟨K,le_rfl,hKT.le⟩ = C ∧
      (∃ v : ℝ → ℝ, (∀ x : Icc K T, v x = velocity z x) ∧
        ∀ x : Icc K T, HasDerivWithinAt v (V x*value z x+F x) (Icc K T) (x:ℝ)) ∧
      value z ⟨T,hKT.le,le_rfl⟩*dp T-velocity z ⟨T,hKT.le,le_rfl⟩*d T = 0) := by
  have hhp := velocity_eq_of_value hKT h hh hd
  obtain ⟨_hSFp, _hkernel, ⟨q, hq, hdq⟩, hSFk, hSFW, huniq⟩ :=
    ScalarMixedInverseCharacterization.of_literal_formula hKT hd hdp hpos S hS F
  constructor
  · rintro rfl
    refine ⟨?_, ⟨fun t => C*dp t+q t, ?_, ?_⟩, ?_⟩
    · change C*value h _+value (S F) _ = C
      rw [hh, hdK, hSFk, mul_one, add_zero]
    · intro x
      change C*dp x+q x = C*velocity h x+velocity (S F) x
      rw [hhp, hq]
    · intro x
      apply (((hdp x x.property).const_mul C).add (hdq x)).congr_deriv
      change C*(V x*d x)+(V x*value (S F) x+F x) = V x*(C*value h x+value (S F) x)+F x
      rw [hh]
      ring
    · change (C*value h _+value (S F) _)*dp T-
        (C*velocity h _+velocity (S F) _)*d T = 0
      rw [hh, hhp]
      calc
        _ = value (S F) ⟨T,hKT.le,le_rfl⟩*dp T-velocity (S F) ⟨T,hKT.le,le_rfl⟩*d T := by ring
        _ = 0 := hSFW
  · rintro ⟨hzK, ⟨v, hv, hdv⟩, hzW⟩
    have heq : z-C • h = S F := by
      apply huniq
      · refine ⟨fun t => v t-C*dp t, fun x => ?_, fun x => ?_⟩
        · change v x-C*dp x = velocity z x-C*velocity h x
          rw [hv, hhp]
        · apply ((hdv x).sub ((hdp x x.property).const_mul C)).congr_deriv
          change (V x*value z x+F x)-C*(V x*d x) = V x*(value z x-C*value h x)+F x
          rw [hh]
          ring
      · change value z _-C*value h _ = 0
        rw [hzK, hh, hdK, mul_one, sub_self]
      · change (value z _-C*value h _)*dp T-(velocity z _-C*velocity h _)*d T = 0
        rw [hh, hhp]
        calc
          _ = value z ⟨T,hKT.le,le_rfl⟩*dp T-velocity z ⟨T,hKT.le,le_rfl⟩*d T := by ring
          _ = 0 := hzW
    exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

end GiantVortex.IntervalC1
end
