module

public import GiantVortex.WeberFiniteMassState
public import GiantVortex.PrivateRawVolterraAffine
import Mathlib.Tactic.Abel

/-! Local tail bounds and factorial homogeneous uniqueness for actual
triangular integrals, plus equality of full jets from position equality. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateRawVolterraTools

open PrivateVolterraOperator PrivateVolterraFactorial PrivateVolterraSeries

theorem triangle_tendsto_zero {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t) (f : Iic c →ᵇ ℝ) :
    Tendsto (fun x : ℝ => ∫ t in Iic x, K x t * PrivateVolterraOperator.extend c f t)
      atBot (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg _))
  · filter_upwards [Iic_mem_atBot c] with x hx
    calc
      ‖∫ t in Iic x, K x t * PrivateVolterraOperator.extend c f t‖ ≤
          ∫ t in Iic x, h t * ‖f‖ := by
        apply norm_integral_le_of_norm_le ((hi.mono_set (Iic_subset_Iic.mpr hx)).mul_const ‖f‖)
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        rw [norm_mul]
        exact mul_le_mul (hb x hx t (ht.trans hx)) (norm_extend_le c f t)
          (norm_nonneg _) ((norm_nonneg _).trans (hb x hx t (ht.trans hx)))
      _ = cumulativeMass h x * ‖f‖ := integral_mul_const _ _
  · simpa only [zero_mul] using (cumulativeMass_tendsto h).mul_const ‖f‖

theorem eq_smul_of_affine {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t) (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (A : ℝ) (f w : Iic c →ᵇ ℝ)
    (hf : ∀ x, f x = A + ∫ t in Iic (x : ℝ), K x t * PrivateVolterraOperator.extend c f t)
    (hw : ∀ x, w x = 1 + ∫ t in Iic (x : ℝ), K x t * PrivateVolterraOperator.extend c w t) :
    f = A • w := by
  let L := operator hK hi hb
  have hfe : f = A • (1 : Iic c →ᵇ ℝ) + L f := by
    apply BoundedContinuousFunction.ext
    intro x
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
    change f x = A + value c K f x
    rw [value_eq_triangle hz]
    exact hf x
  have hwe : w = (1 : Iic c →ᵇ ℝ) + L w := by
    apply BoundedContinuousFunction.ext
    intro x
    change w x = 1 + value c K w x
    rw [value_eq_triangle hz]
    exact hw x
  have hLf : L f = f - A • (1 : Iic c →ᵇ ℝ) := by
    calc
      L f = (A • 1 + L f) - A • 1 := by abel
      _ = f - A • 1 := by rw [← hfe]
  have hLw : L w = w - (1 : Iic c →ᵇ ℝ) := by
    calc
      L w = (1 + L w) - 1 := by abel
      _ = w - 1 := by rw [← hwe]
  have hδ : L (f - A • w) = f - A • w := by
    rw [map_sub, map_smul, hLf, hLw, smul_sub]
    abel
  exact sub_eq_zero.mp (eq_zero_of_homogeneous L (cumulativeMass h c)
    (norm_iterate_le hK hc h0 hi hb hz) (f - A • w) hδ)

theorem state_eq_smul_of_position_eq {c A : ℝ}
    (W U : C(Iic c, ℝ × ℝ))
    (hW : ∀ x : Iic c, HasDerivWithinAt
      (fun t : ℝ => (W ⟨min t c, min_le_right t c⟩).1) (W x).2 (Iic c) (x : ℝ))
    (hU : ∀ x : Iic c, HasDerivWithinAt
      (fun t : ℝ => (U ⟨min t c, min_le_right t c⟩).1) (U x).2 (Iic c) (x : ℝ))
    (hp : ∀ x, (W x).1 = A * (U x).1) : W = A • U := by
  have he : (fun t : ℝ => (W ⟨min t c, min_le_right t c⟩).1) =
      (fun t : ℝ => A * (U ⟨min t c, min_le_right t c⟩).1) :=
    funext (fun t => hp ⟨min t c, min_le_right t c⟩)
  apply ContinuousMap.ext
  intro x
  have h₁ := (hW x).derivWithin (uniqueDiffOn_Iic c x x.property)
  have h₂ := ((hU x).const_mul A).derivWithin (uniqueDiffOn_Iic c x x.property)
  rw [he] at h₁
  apply Prod.ext (hp x)
  exact h₁.symm.trans h₂

end GiantVortex.PrivateRawVolterraTools

end
