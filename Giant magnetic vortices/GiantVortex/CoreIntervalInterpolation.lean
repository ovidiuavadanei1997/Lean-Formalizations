module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! One-sided interpolation retaining an arbitrary small amplitude. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem abs_deriv_le_interval_interpolation {f : ℝ → ℝ} {a b S T x : ℝ}
    (hab : a < b) (hT : 0 ≤ T) (hf : DifferentiableOn ℝ f (Icc a b))
    (hf' : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv f) t)
    (hvalue : ∀ t ∈ Icc a b, |f t| ≤ S)
    (hcurve : ∀ t ∈ Icc a b, |deriv (deriv f) t| ≤ T)
    (hx : x ∈ Icc a b) : |deriv f x| ≤ 2 * S / (b - a) + T * (b - a) := by
  obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope f hab hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  have hzI : z ∈ Icc a b := ⟨hz.1.le, hz.2.le⟩
  have hzbound : |deriv f z| ≤ 2 * S / (b - a) := by
    rw [heq, abs_div, abs_of_pos (sub_pos.mpr hab)]
    apply div_le_div_of_nonneg_right ?_ (sub_pos.mpr hab).le
    have h := (abs_sub (f b) (f a)).trans (add_le_add (hvalue b ⟨hab.le, le_rfl⟩) (hvalue a ⟨le_rfl, hab.le⟩))
    linarith only [h]
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le hf'
    (fun t ht => by simpa only [Real.norm_eq_abs] using hcurve t ht) (convex_Icc a b) hzI hx
  simp only [Real.norm_eq_abs] at hd
  have hdist : |x - z| ≤ b - a := abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2,hz.1,hz.2])
  have hdiff := hd.trans (mul_le_mul_of_nonneg_left hdist hT)
  have htri : |deriv f x| ≤ |deriv f x - deriv f z| + |deriv f z| := by
    simpa only [sub_add_cancel] using abs_add_le (deriv f x - deriv f z) (deriv f z)
  linarith only [htri, hdiff, hzbound]

end GiantVortex.RadialCore
end
