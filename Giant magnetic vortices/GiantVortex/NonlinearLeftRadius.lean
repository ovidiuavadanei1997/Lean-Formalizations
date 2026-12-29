module

public import GiantVortex.NonlinearLeftWeightBounds

/-! The printed radius cancels both polynomial losses in the contraction factor. -/

public section
namespace GiantVortex.NonlinearLeft

theorem radius_coefficient {K p L B ε : ℝ} (hK : 1 ≤ K) :
    6*L*B*(1+K)^p*(ε*(1+K)^(-p))/K +
      21*L*((1+K)^p)^2*(ε*(1+K)^(-p))^2/K^2 =
        6*L*B*ε/K+21*L*ε^2/K^2 := by
  rw [Real.rpow_neg (by linarith only [hK] : 0 ≤ 1+K)]
  field_simp [(Real.rpow_pos_of_pos (by linarith only [hK] : 0 < 1+K) p).ne',
    (zero_lt_one.trans_le hK).ne']

theorem contraction_coefficient_le_third {K L B ε : ℝ}
    (hK : 1 ≤ K) (hL : 0 ≤ L)
    (hlarge : 3*(6*L*B*ε+21*L*ε^2) ≤ K) :
    6*L*B*ε/K+21*L*ε^2/K^2 ≤ 1/3 := by
  have hcubic : 21*L*ε^2/K^2 ≤ 21*L*ε^2/K :=
    div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hK)
      (by nlinarith only [hK, sq_nonneg (K-1)])
  exact (add_le_add le_rfl hcubic).trans ((add_div _ _ _).symm.trans_le
    ((div_le_iff₀ (zero_lt_one.trans_le hK)).mpr (by linarith only [hlarge])))

end GiantVortex.NonlinearLeft
end
