module

public import GiantVortex.RightTangentCanonical

/-! Euclidean estimates for the right-tail parameter and trace coordinates.
The product and function spaces carry the maximum norm in the chart estimates.
We apply the reverse triangle inequality in the Euclidean norm to retain the
inverse bound 8/7. -/

public section
noncomputable section
open Set
namespace GiantVortex.RightTail

/-- Euclidean length of the pair of tail parameters. -/
@[expose] def length2 (x : ℝ × ℝ) := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)

/-- Euclidean length of the four trace coordinates. -/
@[expose] def length4 (x : Fin 4 → ℝ) := Real.sqrt (∑ i, x i ^ 2)

private theorem norm_le_length2 (x : ℝ × ℝ) : ‖x‖ ≤ length2 x :=
  (Prod.norm_def x).le.trans <| max_le
    ((Real.norm_eq_abs x.1).le.trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
    ((Real.norm_eq_abs x.2).le.trans (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))

private theorem length2_eq_norm (x : ℝ × ℝ) : length2 x = ‖Complex.mk x.1 x.2‖ :=
  (Complex.norm_eq_sqrt_sq_add_sq ⟨x.1, x.2⟩).symm

private theorem length2_le_two_norm (x : ℝ × ℝ) : length2 x ≤ 2 * ‖x‖ :=
  calc
    length2 x = ‖Complex.mk x.1 x.2‖ := length2_eq_norm x
    _ ≤ |x.1| + |x.2| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add
      ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le x))
      ((Real.norm_eq_abs _).symm.le.trans (norm_snd_le x))
    _ = _ := (two_mul _).symm

private theorem length2_sub_le (x y : ℝ × ℝ) :
    length2 y - length2 x ≤ length2 (x - y) :=
  calc
    length2 y - length2 x = ‖Complex.mk y.1 y.2‖ - ‖Complex.mk x.1 x.2‖ :=
      congrArg₂ (· - ·) (length2_eq_norm y) (length2_eq_norm x)
    _ ≤ ‖Complex.mk y.1 y.2 - Complex.mk x.1 x.2‖ := norm_sub_norm_le _ _
    _ = ‖Complex.mk x.1 x.2 - Complex.mk y.1 y.2‖ := norm_sub_rev _ _
    _ = _ := Complex.norm_eq_sqrt_sq_add_sq _

private theorem norm_le_length4 (y : Fin 4 → ℝ) : ‖y‖ ≤ length4 y :=
  (pi_norm_le_iff_of_nonempty _).mpr fun i =>
    (Real.norm_eq_abs _).le.trans <| Real.abs_le_sqrt <|
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)

theorem euclidean_operator {M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {c : ℝ}
    (hc : 0 ≤ c) (hm : ‖M‖ ≤ c) (x : ℝ × ℝ) :
    length2 (M x) ≤ 2 * c * length2 x :=
  calc
    length2 (M x) ≤ 2 * ‖M x‖ := length2_le_two_norm _
    _ ≤ 2 * (c * length2 x) := mul_le_mul_of_nonneg_left
      ((M.le_of_opNorm_le hm x).trans (mul_le_mul_of_nonneg_left (norm_le_length2 x) hc))
      zero_le_two
    _ = _ := (mul_assoc _ _ _).symm

theorem euclidean_inverse (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hm : ‖M.toContinuousLinearMap - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 16)
    (x : ℝ × ℝ) : length2 (M.symm x) ≤ (8 / 7) * length2 x :=
  have he : length2 (x - M.symm x) ≤ 2 * (1 / 16) * length2 (M.symm x) := by
    simpa only [sub_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply] using
      euclidean_operator (by norm_num) hm (M.symm x)
  by linarith only [he, length2_sub_le x (M.symm x)]

theorem euclidean_control {x : ℝ × ℝ} {y : Fin 4 → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (h : ‖x‖ ≤ C * ‖y‖) : length2 x ≤ 2 * C * length4 y :=
  calc
    length2 x ≤ 2 * ‖x‖ := length2_le_two_norm _
    _ ≤ 2 * (C * length4 y) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (norm_le_length4 y) hc)) zero_le_two
    _ = _ := (mul_assoc _ _ _).symm

end GiantVortex.RightTail
end
end
