module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Converting the full-core weighted first-jet estimate to polynomial pointwise bounds. -/

public section
namespace GiantVortex.RadialOrigin

theorem core_value_and_first_bounds {f v R r E : ℝ}
    (hf : 0 ≤ f) (hE : 0 ≤ E) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hcore : f + |v| / (1 + R - r) ≤ E) :
    f ≤ E ∧ |v| ≤ (1 + R) * E := by
  have hden : 0 < 1 + R - r := by linarith only [hrR]
  have hfE : f ≤ E := (le_add_of_nonneg_right (div_nonneg (abs_nonneg v) hden.le)).trans hcore
  have hvE : |v| ≤ E * (1 + R - r) :=
    (div_le_iff₀ hden).mp (by linarith only [hcore, hf])
  exact ⟨hfE, hvE.trans ((mul_le_mul_of_nonneg_left (sub_le_self (1 + R) hr) hE).trans_eq
    (mul_comm E (1 + R)))⟩

theorem core_second_bound {f v z R r E K : ℝ}
    (hf : 0 ≤ f) (hE : 0 ≤ E) (hK : 0 ≤ K) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hcore : f + |v| / (1 + R - r) ≤ E) (hsecond : |z| ≤ |v| + K * f) :
    |z| ≤ (1 + R + K) * E := by
  have h := core_value_and_first_bounds hf hE hr hrR hcore
  exact hsecond.trans ((add_le_add h.2 (mul_le_mul_of_nonneg_left h.1 hK)).trans_eq (by ring))

theorem core_weighted_value_bound {f R r E : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hbound : |f| ≤ E) :
    |(1 + (R - r) ^ 2) * f| ≤ (1 + R ^ 2) * E := by
  have hs : (R - r) ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.mpr hrR) (hr.trans hrR)).mpr (sub_le_self R hr)
  simpa only [abs_mul, abs_of_nonneg (add_nonneg zero_le_one (sq_nonneg (R - r)))] using
    (mul_le_mul (add_le_add le_rfl hs) hbound (abs_nonneg f)
      (add_nonneg zero_le_one (sq_nonneg R)))

end GiantVortex.RadialOrigin
end
