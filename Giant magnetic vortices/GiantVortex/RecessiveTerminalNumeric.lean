module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical estimates for the terminal Langer jet and its Wronskian. -/

public section
namespace GiantVortex.RecessiveSelection

/-- Scalar clearing-out controls the normalized Langer jet with its explicit
square-root radius factor. -/
theorem langer_jet_bound {s p η K φ z Q : ℝ}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hη : 1 ≤ η) (hK : 1 ≤ K)
    (hscale : η ≤ K * p) (hφ : 0 ≤ φ)
    (hclear : φ + |z| / (1 + η) ≤ Q) :
    |s * φ| + |s * z - φ / (2 * s)| / p ≤ 4 * K * s * Q := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hη0 : 0 < 1 + η := by linarith only [hη]
  have hQ : 0 ≤ Q := (add_nonneg hφ (div_nonneg (abs_nonneg z) hη0.le)).trans hclear
  have hφQ : φ ≤ Q := (le_add_of_nonneg_right (div_nonneg (abs_nonneg z) hη0.le)).trans hclear
  have hz : |z| / (1 + η) ≤ Q := (le_add_of_nonneg_left hφ).trans hclear
  have hzQ : |z| ≤ 2 * K * p * Q := calc
    |z| ≤ Q * (1 + η) := (div_le_iff₀ hη0).mp hz
    _ ≤ Q * (2 * (K * p)) := mul_le_mul_of_nonneg_left (by linarith only [hη, hscale]) hQ
    _ = _ := by ring
  have hzp : |z| / p ≤ 2 * K * Q := (div_le_iff₀ hp0).mpr (by nlinarith only [hzQ])
  have hsmall : φ / (2 * s) / p ≤ s * Q := calc
    φ / (2 * s) / p ≤ φ := (div_le_self (div_nonneg hφ (by positivity)) hp).trans
      (div_le_self hφ (by linarith only [hs]))
    _ ≤ Q := hφQ
    _ ≤ s * Q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hQ
  calc
    |s * φ| + |s * z - φ / (2 * s)| / p ≤
        s * φ + (s * |z| + φ / (2 * s)) / p := by
      rw [abs_of_nonneg (mul_nonneg hs0.le hφ)]
      exact add_le_add_right (div_le_div_of_nonneg_right
        (by simpa only [abs_mul, abs_of_pos hs0, abs_of_nonneg (div_nonneg hφ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0.le))]
          using abs_sub (s * z) (φ / (2 * s))) hp0.le) _
    _ = s * φ + s * (|z| / p) + φ / (2 * s) / p := by ring
    _ ≤ s * Q + s * (2 * K * Q) + s * Q :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hφQ hs0.le)
        (mul_le_mul_of_nonneg_left hzp hs0.le)) hsmall
    _ ≤ 4 * K * s * Q := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hs0.le hQ)]

/-- Terminal normalized jets bound the growing coefficient through its
Wronskian. The left growing normalization contributes at most one. -/
theorem terminal_wronskian_bound {p d dp ψ ψp g E X : ℝ}
    (hp : 0 < p) (hE : 0 ≤ E) (hg : g ≤ 1)
    (hd : |d| ≤ E) (hdp : |dp| ≤ 2 * p * E)
    (hψ : |ψ| + |ψp| / p ≤ X) :
    |d * ψp - dp * ψ| * g ≤ 3 * p * E * X := by
  have hX : 0 ≤ X := (add_nonneg (abs_nonneg ψ) (div_nonneg (abs_nonneg ψp) hp.le)).trans hψ
  have hv : |ψ| ≤ X := (le_add_of_nonneg_right (div_nonneg (abs_nonneg ψp) hp.le)).trans hψ
  have hj : |ψp| ≤ p * X := by
    have h := (div_le_iff₀ hp).mp ((le_add_of_nonneg_left (abs_nonneg ψ)).trans hψ)
    simpa only [mul_comm X p] using h
  calc
    |d * ψp - dp * ψ| * g ≤ |d * ψp - dp * ψ| := mul_le_of_le_one_right (abs_nonneg _) hg
    _ ≤ |d| * |ψp| + |dp| * |ψ| := by simpa only [abs_mul] using abs_sub (d * ψp) (dp * ψ)
    _ ≤ E * (p * X) + (2 * p * E) * X := by gcongr
    _ = _ := by ring

end GiantVortex.RecessiveSelection
end
