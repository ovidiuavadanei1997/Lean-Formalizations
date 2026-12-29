module

public import GiantVortex.RightComparisonData

/-! The saturating norm on the exterior jets. Each paired supremum is finite
before the three orders are summed. -/

public section
open Set GiantVortex.PairedHalfLineC2
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {R : ℝ}

private theorem comparison_size_eq (u : ExteriorC2Space β K) (j : Fin 3)
    (y : Ici (K : ℝ)) : sizeAt u j y = ‖u.val j y‖ :=
  have h (p t : ℝ) : Real.exp (p * (y : ℝ)) * |expWeight K p y * t| = |t| := by
    simp only [expWeight, ContinuousMap.coe_mk, abs_mul, abs_inv, Real.abs_exp, neg_mul,
      Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]
  calc
    _ = |(u.val j y).fst| + |(u.val j y).snd| :=
      congrArg₂ (· + ·) (h (Real.sqrt 2) _) (h (Real.sqrt (2 * (β : ℝ))) _)
    _ = _ := by rw [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem comparison_weight_lower (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (y : Ici (K : ℝ)) : 1 / (R + (K : ℝ)) ≤ weight R K y :=
  have hd := hK.trans (le_add_of_nonneg_left (zero_le_one.trans hR))
  le_min (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (add_le_add_right y.property 1))
    (zero_le_one.trans hd)) ((div_le_one (zero_lt_one.trans_le hd)).mpr hd)

private theorem comparison_weight_pos (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (y : Ici (K : ℝ)) : 0 < weight R K y :=
  (one_div_pos.mpr (add_pos (zero_lt_one.trans_le hR) K.property)).trans_le
    (comparison_weight_lower hK hR y)

private theorem comparison_quotient_le (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (u : ExteriorC2Space β K) (j : Fin 3) (y : Ici (K : ℝ)) :
    sizeAt u j y / weight R K y ≤ (R + (K : ℝ)) * ‖u.val j‖ :=
  have hd := add_pos (zero_lt_one.trans_le hR) K.property
  calc
    _ ≤ ‖u.val j y‖ / weight R K y := le_of_eq (congrArg (· / _) (comparison_size_eq u j y))
    _ ≤ ‖u.val j y‖ / (1 / (R + (K : ℝ))) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (one_div_pos.mpr hd)
        (comparison_weight_lower hK hR y)
    _ = (R + (K : ℝ)) * ‖u.val j y‖ := by rw [one_div, div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((u.val j).norm_coe_le_norm y) hd.le

private theorem comparison_quotient_le_sup (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (u : ExteriorC2Space β K) (j : Fin 3) (y : Ici (K : ℝ)) :
    sizeAt u j y / weight R K y ≤ ⨆ x : Ici (K : ℝ), sizeAt u j x / weight R K x :=
  have hb : BddAbove (range (fun x : Ici (K : ℝ) => sizeAt u j x / weight R K x)) :=
    ⟨(R + (K : ℝ)) * ‖u.val j‖, fun _ ⟨x, hx⟩ => hx ▸ comparison_quotient_le hK hR u j x⟩
  le_ciSup hb y

private theorem comparison_sup_nonneg (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (u : ExteriorC2Space β K) (j : Fin 3) :
    0 ≤ ⨆ y : Ici (K : ℝ), sizeAt u j y / weight R K y :=
  let x : Ici (K : ℝ) := ⟨K, le_rfl⟩
  (div_nonneg ((norm_nonneg _).trans_eq (comparison_size_eq u j x).symm)
    (comparison_weight_pos hK hR x).le).trans (comparison_quotient_le_sup hK hR u j x)

theorem wNorm_nonneg (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R) (u : ExteriorC2Space β K) :
    0 ≤ wNorm R u :=
  Finset.sum_nonneg fun j _ => comparison_sup_nonneg hK hR u j

theorem wNorm_le (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R) (u : ExteriorC2Space β K) :
    wNorm R u ≤ (R + (K : ℝ)) * ‖u‖ :=
  calc
    _ ≤ ∑ j : Fin 3, (R + (K : ℝ)) * ‖u.val j‖ :=
      Finset.sum_le_sum fun j _ => ciSup_le (comparison_quotient_le hK hR u j)
    _ = _ := (Finset.mul_sum _ _ _).symm.trans
      (congrArg ((R + (K : ℝ)) * ·) (PiLp.norm_eq_of_L1 u.val).symm)

theorem wNorm_add (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R) (u v : ExteriorC2Space β K) :
    wNorm R (u + v) ≤ wNorm R u + wNorm R v :=
  have h (j : Fin 3) (y : Ici (K : ℝ)) :
      sizeAt (u + v) j y ≤ sizeAt u j y + sizeAt v j y :=
    (comparison_size_eq (u + v) j y).trans_le
      ((norm_add_le (u.val j y) (v.val j y)).trans_eq
        (congrArg₂ (· + ·) (comparison_size_eq u j y).symm (comparison_size_eq v j y).symm))
  calc
    _ ≤ ∑ j : Fin 3, ((⨆ y : Ici (K : ℝ), sizeAt u j y / weight R K y) +
          (⨆ y : Ici (K : ℝ), sizeAt v j y / weight R K y)) :=
      Finset.sum_le_sum fun j _ => ciSup_le fun y =>
        (div_le_div_of_nonneg_right (h j y) (comparison_weight_pos hK hR y).le).trans
          ((add_div _ _ _).trans_le (add_le_add (comparison_quotient_le_sup hK hR u j y)
            (comparison_quotient_le_sup hK hR v j y)))
    _ = _ := Finset.sum_add_distrib

theorem wNorm_smul (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R) (a : ℝ)
    (u : ExteriorC2Space β K) : wNorm R (a • u) ≤ |a| * wNorm R u :=
  have h (j : Fin 3) (y : Ici (K : ℝ)) :
      sizeAt (a • u) j y = |a| * sizeAt u j y :=
    (comparison_size_eq (a • u) j y).trans
      ((norm_smul a (u.val j y)).trans
        (congrArg₂ (· * ·) (Real.norm_eq_abs _) (comparison_size_eq u j y).symm))
  calc
    _ ≤ ∑ j : Fin 3, |a| * (⨆ y : Ici (K : ℝ), sizeAt u j y / weight R K y) :=
      Finset.sum_le_sum fun j _ => ciSup_le fun y : Ici (K : ℝ) =>
        ((congrArg (· / weight R K y) (h j y)).trans (mul_div_assoc _ _ _)).trans_le
          (mul_le_mul_of_nonneg_left (comparison_quotient_le_sup hK hR u j y) (abs_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem sizeAt_le (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (u : ExteriorC2Space β K) (j : Fin 3) (y : Ici (K : ℝ)) :
    sizeAt u j y ≤ wNorm R u * weight R K y :=
  (div_le_iff₀ (comparison_weight_pos hK hR y)).mp
    ((comparison_quotient_le_sup hK hR u j y).trans
      (Finset.single_le_sum (fun i _ => comparison_sup_nonneg hK hR u i) (Finset.mem_univ j)))

theorem wNorm_of_bound (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    {u : ExteriorC2Space β K} {A : ℝ}
    (h : ∀ j y, sizeAt u j y ≤ A * weight R K y) : wNorm R u ≤ 3 * A :=
  calc
    _ ≤ ∑ _j : Fin 3, A := Finset.sum_le_sum fun j _ => ciSup_le fun y =>
      (div_le_iff₀ (comparison_weight_pos hK hR y)).mpr (h j y)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem wNorm_zero (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R) (β : Ioo (0 : ℝ) 4) :
    wNorm R (0 : ExteriorC2Space β K) = 0 :=
  have hz : ‖(0 : ExteriorC2Space β K)‖ = 0 := norm_zero
  le_antisymm ((wNorm_le hK hR _).trans_eq
    ((congrArg ((R + (K : ℝ)) * ·) hz).trans (mul_zero _))) (wNorm_nonneg hK hR _)

end GiantVortex.RightTail
end
