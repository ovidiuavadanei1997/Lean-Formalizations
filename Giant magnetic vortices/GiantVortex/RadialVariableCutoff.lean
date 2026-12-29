module

public import GiantVortex.RadialCoreEnergyAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Algebra for the manuscript's variable cutoff, with its magnetic contribution retained. -/

public section
namespace GiantVortex.RadialCore

theorem variable_cutoff_coefficient {x R L a : ℝ} (hR : 0 < R) (hx : 0 < x)
    (hL : 2 ≤ L) (hxR : x ≤ (1 - 1 / L) * R)
    (ha : 1 - x ^ 2 / R ^ 2 ≤ a) : x ^ 2 ≤ (L * R) ^ 2 * a ^ 2 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hi0 : 0 ≤ 1 / L := by positivity
  have hi1 : 1 / L ≤ 1 := (div_le_iff₀ hLpos).mpr (by linarith only [hL])
  have hθ0 : 0 ≤ 1 - 1 / L := sub_nonneg.mpr hi1
  have hθ1 : 1 - 1 / L ≤ 1 := by linarith only [hi0]
  have hx2 := (sq_le_sq₀ hx.le (mul_nonneg hθ0 hR.le)).mpr hxR
  have hquot : x ^ 2 / R ^ 2 ≤ (1 - 1 / L) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by nlinarith only [hx2])
  have hi2 : (1 / L) ^ 2 ≤ 1 / L := by nlinarith only [hi0, hi1]
  have hai : 1 / L ≤ a := by nlinarith only [ha, hquot, hi2]
  have haL : 1 ≤ L * a := by
    have h := (div_le_iff₀ hLpos).mp hai
    simpa only [one_mul, mul_comm] using h
  have hasq : 1 ≤ (L * a) ^ 2 := by nlinarith only [haL]
  have hxR' : x ≤ R := hxR.trans (by nlinarith only [hθ1, hR.le])
  have hxR2 := (sq_le_sq₀ hx.le hR.le).mpr hxR'
  have hprod := mul_le_mul_of_nonneg_left hasq (sq_nonneg R)
  nlinarith only [hxR2, hprod]

theorem magnetic_add_le_scaled_sum {m g q p k t : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (hk : 0 ≤ k) (ht : t ≤ p + k * q) :
    m + q + t ≤ (1 + k) * (m + g + q + p) := by
  nlinarith only [ht, hg, mul_nonneg hk (add_nonneg (add_nonneg hm hg) hp)]

end GiantVortex.RadialCore
end
