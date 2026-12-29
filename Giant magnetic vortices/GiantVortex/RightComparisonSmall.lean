module

public import GiantVortex.RightComparisonData
import GiantVortex.SaturatingBesselParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport to the cutoff absorbs the weight in one of the three
remaining source decay factors. This leaves two factors for smallness. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

theorem transport_decay {ρ K R t : ℝ} (hρ : 0 < ρ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (ht : K ≤ t) :
    (R+K) * weight R K t * Real.exp (-(3*ρ)*t) ≤
      (1+1/ρ) * Real.exp (-(2*ρ)*K) := by
  have hp : 0 < R + K := by linarith
  have hw := saturating_weight_transport K R K t hK hR le_rfl ht
  rw [(RadialExterior.saturating_weight_at_cutoff hK hR).1] at hw
  have hw' : (R+K) * weight R K t ≤ 1 + t := by
    refine (mul_le_mul_of_nonneg_left hw hp.le).trans ?_
    rw [mul_left_comm, mul_one_div, div_self hp.ne', mul_one]
    linarith
  have he₁ : 1 ≤ Real.exp (ρ*t) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hρ.le (zero_le_one.trans (hK.trans ht)))
  have he₂ : t ≤ 1 / ρ * Real.exp (ρ*t) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hρ]
    linarith only [Real.add_one_le_exp (ρ*t)]
  have he : 1+t ≤ (1+1/ρ) * Real.exp (ρ*t) := by
    rw [add_mul, one_mul]
    exact add_le_add he₁ he₂
  refine (mul_le_mul_of_nonneg_right (hw'.trans he) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left ht hρ.le])) (by positivity)

theorem comparison_cutoff {ρ B c : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ K : ℝ, T ≤ K →
      c * ((34*B + 21*B^2) * ((1+1/ρ) * Real.exp (-(2*ρ)*K))) ≤ 1/32 ∧
      c * ((34*B + 21*B^2) * Real.exp (-(3*ρ)*K)) ≤ 1/32 := by
  let A := c * (34*B + 21*B^2) * (1+1/ρ)
  have hd : Tendsto (fun t : ℝ => Real.exp (-(2*ρ)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos (by norm_num) hρ)))
  have ht : Tendsto (fun t : ℝ => A * Real.exp (-(2*ρ)*t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul A
  obtain ⟨L,hL⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)))
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro K hK
  have h := (hL K ((le_max_right _ _).trans hK)).le
  simp only [A, mul_assoc] at h
  refine ⟨h, le_trans ?_ h⟩
  have hk : 0 ≤ K := zero_le_one.trans ((le_max_left _ _).trans hK)
  have hx : Real.exp (-(3*ρ)*K) ≤ (1+1/ρ)*Real.exp (-(2*ρ)*K) :=
    (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hρ.le hk])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [one_div_pos.mpr hρ]))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) hc.le

end GiantVortex.RightTail
end
