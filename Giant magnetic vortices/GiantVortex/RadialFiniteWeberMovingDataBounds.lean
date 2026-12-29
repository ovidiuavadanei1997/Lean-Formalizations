module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical consequences of the actual moving-core estimates. -/

public section
namespace GiantVortex.RadialFiniteWeber

/-- The coarse source localization supplies a common positive magnetic slope. -/
theorem moving_data_b_bounds {βlo β b : ℝ}
    (hlo : 0 < βlo) (hlo1 : βlo ≤ 1) (hloβ : βlo ≤ β) (hβ4 : β < 4)
    (hclose : |b - Real.sqrt β| < Real.sqrt βlo / 2) :
    Real.sqrt βlo / 2 ≤ b ∧ b ≤ 3 := by
  have hlower := Real.sqrt_le_sqrt hloβ
  have hupper : Real.sqrt β < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hslo : Real.sqrt βlo ≤ 1 := by nlinarith [Real.sq_sqrt hlo.le, Real.sqrt_nonneg βlo]
  have hcloseb := abs_lt.mp hclose
  constructor <;> linarith

/-- The source magnetic remainder is small relative to its positive linear part. -/
theorem moving_data_gamma_lower {m C R η e b G : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hR : 0 < R) (hη : 1 ≤ η) (he : e ≤ 1)
    (hb : m ≤ b) (hscale : 4 * C * η ≤ m * R)
    (hsmall : 4 * C ≤ m * η) (hlarge : 8 ≤ m * η)
    (hG : |G - b * η| ≤ C * (η ^ 2 / R + e / (1 + η))) :
    4 ≤ G ∧ η ≤ (4 / m) * (G / 2) := by
  have hη0 : 0 ≤ η := by linarith
  have hfrac : e / (1 + η) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hquad : C * (η ^ 2 / R) ≤ m * η / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hR).mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hη0]
  have herr : C * (η ^ 2 / R + e / (1 + η)) ≤ m * η / 2 := by nlinarith [mul_le_mul_of_nonneg_left hfrac hC]
  have hGlo : m * η / 2 ≤ G := by nlinarith [(abs_le.mp hG).1, mul_le_mul_of_nonneg_right hb hη0]
  refine ⟨by linarith, ?_⟩
  have hratio : η ≤ (2 * G) / m := (le_div_iff₀ hm).mpr (by linarith)
  convert hratio using 1
  ring

/-- The source jet/Gaussian estimates give the coarse scaled data needed by the symbol. -/
theorem moving_data_scaled_jet_bounds {C R η e A b G₁ G₂ φ : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hη : 1 ≤ η) (hηR : η ≤ R)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hb0 : 0 ≤ b) (hb3 : b ≤ 3)
    (hequad : η ^ 2 * e ≤ A) (heweighted : η * (1 + η) * e ≤ 2 * A)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ C * e)
    (hG₁ : |G₁ - b| ≤ C * (η / R + e))
    (hG₂ : |G₂| ≤ C * (1 / R + η / R ^ 2 + (1 + η) * e)) :
    |G₁| ≤ 3 + 2 * C ∧ η * |G₂| ≤ C * (2 + 2 * A) ∧
      η ^ 2 * φ ^ 2 ≤ C ^ 2 * A := by
  have hη0 : 0 ≤ η := by linarith
  have hratio : η / R ≤ 1 := (div_le_one hR).mpr hηR
  have hratioSq : η ^ 2 / R ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr ((sq_le_sq₀ hη0 hR.le).mpr hηR)
  have hfirst : |G₁ - b| ≤ 2 * C := hG₁.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hratio he1) hC])
  have hfirstAbs : |G₁| ≤ 3 + 2 * C := by have hh := abs_le.mp hfirst; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsecond : η * |G₂| ≤ C * (2 + 2 * A) := calc
    η * |G₂| ≤ η * (C * (1 / R + η / R ^ 2 + (1 + η) * e)) := mul_le_mul_of_nonneg_left hG₂ hη0
    _ = C * (η / R + η ^ 2 / R ^ 2 + η * (1 + η) * e) := by ring
    _ ≤ C * (2 + 2 * A) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hφsq : φ ^ 2 ≤ (C * e) ^ 2 := (sq_le_sq₀ hφ0 (mul_nonneg hC he0)).mpr hφ
  have hesq : e ^ 2 ≤ e := by nlinarith
  have hscalar : η ^ 2 * φ ^ 2 ≤ C ^ 2 * A := calc
    η ^ 2 * φ ^ 2 ≤ η ^ 2 * (C * e) ^ 2 := mul_le_mul_of_nonneg_left hφsq (sq_nonneg η)
    _ = C ^ 2 * (η ^ 2 * e ^ 2) := by ring
    _ ≤ C ^ 2 * (η ^ 2 * e) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hesq (sq_nonneg η)) (sq_nonneg C)
    _ ≤ C ^ 2 * A := mul_le_mul_of_nonneg_left hequad (sq_nonneg C)
  exact ⟨hfirstAbs, hsecond, hscalar⟩

end GiantVortex.RadialFiniteWeber
end
