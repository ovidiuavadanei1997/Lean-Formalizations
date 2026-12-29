module

public import GiantVortex.CoreIntervalInterpolation
public import GiantVortex.RadialLangerCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Local Langer interpolation with amplitude and scale retained explicitly. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem scalar_jet_of_local_langer_bounds {f : ℝ → ℝ} {R u t S H : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hR : 0 ≤ R) (hu : 1 ≤ u)
    (hRu : R ≤ 4 * u) (ht : 1 ≤ t) (ha : 0 < u - t⁻¹)
    (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hvalue : ∀ r ∈ Icc (u - t⁻¹) u,
      |Real.sqrt r * f r| ≤ Real.sqrt R * S)
    (hcurve : ∀ r ∈ Icc (u - t⁻¹) u,
      |deriv (deriv (fun r => Real.sqrt r * f r)) r| ≤
        H * t ^ 2 * (Real.sqrt R * S)) :
    |f u| + |deriv f u| / t ≤ (8 + 2 * H) * S := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hlen : u - t⁻¹ < u := sub_lt_self u (inv_pos.mpr ht0)
  have hsub : Icc (u - t⁻¹) u ⊆ Ioi (0 : ℝ) := fun r hr => ha.trans_le hr.1
  have hψ : ContDiffOn ℝ 2 (fun r => Real.sqrt r * f r) (Ioi 0) :=
    (contDiffOn_id.sqrt (fun r hr => ne_of_gt hr)).mul hf
  have hψd := hψ.differentiableOn (by norm_num)
  have hψdd := (hψ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one
  have hi := abs_deriv_le_interval_interpolation hlen (by positivity : 0 ≤ H * t ^ 2 * (Real.sqrt R * S))
    (hψd.mono hsub) (fun r hr => hψdd.differentiableAt (Ioi_mem_nhds (hsub hr)))
    hvalue hcurve (show u ∈ Icc (u - t⁻¹) u from ⟨hlen.le, le_rfl⟩)
  have hi' : |deriv (fun r => Real.sqrt r * f r) u| ≤
      (2 + H) * Real.sqrt R * S * t := by
    calc
      _ ≤ 2 * (Real.sqrt R * S) / (u - (u - t⁻¹)) +
          (H * t ^ 2 * (Real.sqrt R * S)) * (u - (u - t⁻¹)) := hi
      _ = _ := by field_simp [ne_of_gt ht0]; ring
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hroot : Real.sqrt R ≤ 2 * Real.sqrt u := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg R) (mul_nonneg (by norm_num) (Real.sqrt_nonneg u))).mp
    rw [mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hu0.le]
    norm_num only [OfNat.ofNat]
    exact hRu
  have hv := hvalue u ⟨hlen.le, le_rfl⟩
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)] at hv
  have hv2 : |f u| ≤ 2 * S := by
    apply (mul_le_mul_iff_right₀ hsu).mp
    have hbound := hv.trans (mul_le_mul_of_nonneg_right hroot hS)
    nlinarith only [hbound]
  have hd := langer_hasDerivAt hu0
    (((hf.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu0)).hasDerivAt)
  have hid : Real.sqrt u * deriv f u =
      deriv (fun r => Real.sqrt r * f r) u - f u / (2 * Real.sqrt u) := by
    linarith only [hd.deriv]
  have hterm : |f u| / (2 * Real.sqrt u) ≤ Real.sqrt u * S := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt u)).mpr
    calc
      |f u| ≤ 2 * S := hv2
      _ ≤ 2 * u * S := by nlinarith only [mul_le_mul_of_nonneg_right hu hS]
      _ = Real.sqrt u * S * (2 * Real.sqrt u) := by
        rw [show Real.sqrt u * S * (2 * Real.sqrt u) = 2 * (Real.sqrt u) ^ 2 * S by ring,
          Real.sq_sqrt hu0.le]
  have hpsi : |deriv (fun r => Real.sqrt r * f r) u| ≤
      2 * (2 + H) * Real.sqrt u * S * t := by
    apply hi'.trans
    have h := mul_le_mul_of_nonneg_right hroot (show 0 ≤ (2 + H) * S * t by positivity)
    nlinarith only [h]
  have hweighted : Real.sqrt u * |deriv f u| ≤
      Real.sqrt u * ((6 + 2 * H) * S * t) := by
    rw [← abs_of_nonneg hsu.le, ← abs_mul, hid, abs_of_pos hsu]
    have htriangle := abs_sub (deriv (fun r => Real.sqrt r * f r) u) (f u / (2 * Real.sqrt u))
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt u)] at htriangle
    have hSt := mul_le_mul_of_nonneg_left ht (mul_nonneg hsu.le hS)
    have hnon := mul_nonneg hsu.le hS
    nlinarith only [htriangle, hpsi, hterm, hSt, hnon]
  have hderiv : |deriv f u| / t ≤ (6 + 2 * H) * S := by
    apply (div_le_iff₀ ht0).mpr
    exact (mul_le_mul_iff_right₀ hsu).mp hweighted
  linarith only [hv2, hderiv]

theorem quarter_core_interval_geometry {R η r : ℝ}
    (hR : 4 ≤ R) (hη : 1 ≤ η) (hηR : η ≤ R / 4)
    (hr : r ∈ Icc (R - η - (1 + η)⁻¹) (R - η)) :
    R / 2 ≤ r ∧ 1 ≤ r ∧ η ≤ R - r ∧ 1 + (R - r) ≤ 2 * (1 + η) := by
  have ht : 1 ≤ 1 + η := by linarith only [hη]
  have hd : (1 + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hhalf : R / 2 ≤ r := by linarith only [hr.1, hηR, hR, hd]
  exact ⟨hhalf, by linarith only [hhalf, hR], by linarith only [hr.2],
    by linarith only [hr.1, hd, hη]⟩

theorem langer_coefficient_abs_le {γ β φ u t G B : ℝ}
    (hu : 1 ≤ u) (ht : 1 ≤ t) (hβ0 : 0 ≤ β) (hβB : β ≤ B)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hG : 0 ≤ G) (hγ : |γ| ≤ G * t) :
    |γ ^ 2 + β * (φ ^ 2 - 1) - 1 / (4 * u ^ 2)| ≤
      (G ^ 2 + B + 1) * t ^ 2 := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1).trans ht
  have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht, sq_nonneg (t - 1)]
  have hφsq : φ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hφ0 hφ1 2
  have hβterm : |β * (φ ^ 2 - 1)| ≤ B := by
    rw [abs_mul, abs_of_nonneg hβ0, abs_of_nonpos (sub_nonpos.mpr hφsq)]
    nlinarith only [hβB, mul_nonneg hβ0 (sq_nonneg φ)]
  have hrecip0 : 0 < 1 / (4 * u ^ 2) := by positivity
  have hrecip : 1 / (4 * u ^ 2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * u ^ 2)).mpr
    nlinarith only [hu, sq_nonneg (u - 1)]
  have hγsq : γ ^ 2 ≤ G ^ 2 * t ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg γ) (mul_nonneg hG ht0)).mpr hγ
  have hsum := abs_sub (γ ^ 2 + β * (φ ^ 2 - 1)) (1 / (4 * u ^ 2))
  have hadd := abs_add_le (γ ^ 2) (β * (φ ^ 2 - 1))
  rw [abs_of_nonneg (sq_nonneg γ)] at hadd
  rw [abs_of_pos hrecip0] at hsum
  have hcoeff : |γ ^ 2 + β * (φ ^ 2 - 1) - 1 / (4 * u ^ 2)| ≤ γ ^ 2 + B + 1 := by
    linarith only [hsum, hadd, hβterm, hrecip]
  have hBscale := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ B + 1 by linarith only [hβ0, hβB])
  nlinarith only [hcoeff, hγsq, hBscale]

end GiantVortex.RadialCore
end
