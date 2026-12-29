module

public import GiantVortex.HalfLineNonlinearLeftSources

/-! Bounded continuous coefficients of the normalized quadratic and cubic
sources on the whole half-line. -/

noncomputable section
public section
open Set
open scoped BoundedContinuousFunction
namespace GiantVortex.NonlinearLeft

theorem exists_normalized_source_coefficients {K c p B : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2*c*K^2) (hB : 0 ≤ B)
    (G : C(Ici K, ℝ)) (hG : ∀ x, |G x| ≤ B*(1+(x:ℝ))) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    ∃ A D : Ici K →ᵇ ℝ,
      (∀ x, A x = G x*w x/(1+(x:ℝ)) ∧ D x = (w x)^2/(1+(x:ℝ))) ∧
      ‖A‖ ≤ B*(1+K)^p ∧ ‖D‖ ≤ ((1+K)^p)^2 := by
  intro ha w
  have hx : ∀ x : Ici K, 1 ≤ 1+(x:ℝ) := fun x =>
    le_add_of_nonneg_right ((zero_le_one.trans hK).trans x.property)
  have hw : ∀ x : Ici K, 0 ≤ w x ∧ w x ≤ (1+K)^p := fun x =>
    ⟨(HalfLineGaussian.weight_pos ha c p x).le, gaussian_weight_le hc hK hcut x.property⟩
  have hAc : Continuous (fun x : Ici K => G x*w x/(1+(x:ℝ))) :=
    (G.continuous.mul w.continuous).div (continuous_const.add continuous_subtype_val)
      (fun x => (zero_lt_one.trans_le (hx x)).ne')
  have hDc : Continuous (fun x : Ici K => (w x)^2/(1+(x:ℝ))) :=
    (w.continuous.pow 2).div (continuous_const.add continuous_subtype_val)
      (fun x => (zero_lt_one.trans_le (hx x)).ne')
  have hAb : ∀ x : Ici K, ‖G x*w x/(1+(x:ℝ))‖ ≤ B*(1+K)^p := by
    intro x
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hw x).1,
      abs_of_pos (zero_lt_one.trans_le (hx x)), div_le_iff₀ (zero_lt_one.trans_le (hx x))]
    exact (mul_le_mul (hG x) (hw x).2 (hw x).1
      (mul_nonneg hB (zero_le_one.trans (hx x)))).trans_eq (by ring)
  have hDb : ∀ x : Ici K, ‖(w x)^2/(1+(x:ℝ))‖ ≤ ((1+K)^p)^2 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans (hx x))),
      div_le_iff₀ (zero_lt_one.trans_le (hx x))]
    exact (pow_le_pow_left₀ (hw x).1 (hw x).2 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (hx x))
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hAc _ hAb,
    BoundedContinuousFunction.ofNormedAddCommGroup _ hDc _ hDb,
    fun _ => ⟨rfl,rfl⟩,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hAc (mul_nonneg hB (by positivity)) hAb,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hDc (sq_nonneg _) hDb⟩

end GiantVortex.NonlinearLeft
end
