module

public import GiantVortex.CoreMagneticHalfCoreJets
public import GiantVortex.CoreMagneticLinearBound
public import GiantVortex.RadialReflectionDerivatives
public import GiantVortex.RadialSharpMagneticBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual inward magnetic jets from sharp radial remainder bounds. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem magnetic_jets_of_sharp_remainder {a : ℝ → ℝ} {n R η K C E : ℝ}
    (ha : ContDiffOn ℝ 2 a (Ioi 0)) (hn : 0 ≤ n)
    (hR : 1 ≤ R) (hη : 0 ≤ η) (hhalf : η ≤ R / 2)
    (hscale : n ≤ K * R ^ 2) (hC : 0 ≤ C) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (ha0 : 0 ≤ a (R - η))
    (hq0 : 0 ≤ a (R - η) - (1 - (R - η) ^ 2 / R ^ 2))
    (hq : a (R - η) - (1 - (R - η) ^ 2 / R ^ 2) ≤ C * E / (R * (1 + η)))
    (hd : |deriv (fun r => a r - (1 - r ^ 2 / R ^ 2)) (R - η)| ≤ C * E / R) :
    let Γ : ℝ → ℝ := fun t => n / (R - t) * a (R - t)
    |Γ η - (2 * n / R ^ 2) * η| ≤ 2 * K * (η ^ 2 / R) + 2 * K * C * E / (1 + η) ∧
    |deriv Γ η - 2 * n / R ^ 2| ≤ 8 * K * (η / R) + 6 * K * C * E ∧
    |Γ η| ≤ (2 * K * (2 + C)) * (1 + η) ∧
    |deriv Γ η| ≤ 10 * K + 6 * K * C := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hu : 0 < R - η := by linarith only [hR0,hhalf]
  have hw : 0 < 1 + η := by linarith only [hη]
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hn.trans hscale) (sq_pos_of_pos hR0)
  have hk : n / R ^ 2 ≤ K := (div_le_iff₀ (sq_pos_of_pos hR0)).mpr hscale
  have hda := (ha.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hu)
  have herrors := magnetic_errors_on_half_core hn hR hη hhalf hscale (mul_nonneg hC hE) hq0 hq (by rw [← deriv_magnetic_remainder hda]; exact hd)
  have hΓd := RadialTranslationCalculus.deriv_weighted_reflect (n := n) ha hu
  have hCE : C * E ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE1 hC
  have hRq : R * (a (R - η) - (1 - (R - η) ^ 2 / R ^ 2)) ≤ C := by
    have hprod := (le_div_iff₀ (mul_pos hR0 hw)).mp hq
    have hpos := mul_nonneg (mul_nonneg hR0.le hq0) hη
    nlinarith only [hprod,hpos,hCE]
  have hΓ := magnetic_linear_bound_of_scaled_remainder hn hR0 hu (by linarith only [hhalf]) (by linarith only [hη]) ha0 hC hscale hRq
  have hΓ' : |deriv (fun t => n / (R - t) * a (R - t)) η - 2 * n / R ^ 2| ≤ 8 * K * (η / R) + 6 * K * C * E := by
    rw [hΓd]
    convert herrors.2 using 1; ring
  have hb0 : 0 ≤ 2 * n / R ^ 2 := by positivity
  have hb : 2 * n / R ^ 2 ≤ 2 * K := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 2 by norm_num)
  have hx : η / R ≤ 1 := (div_le_iff₀ hR0).mpr (by linarith only [hhalf,hR0])
  have hfirst : |deriv (fun t => n / (R - t) * a (R - t)) η| ≤ 10 * K + 6 * K * C := by
    have ht := abs_add_le (deriv (fun t => n / (R - t) * a (R - t)) η - 2 * n / R ^ 2) (2 * n / R ^ 2)
    rw [sub_add_cancel, abs_of_nonneg hb0] at ht
    have hx' := mul_le_mul_of_nonneg_left hx (show 0 ≤ 8 * K by positivity)
    have he' := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 6 * K * C by positivity)
    nlinarith only [ht,hΓ',hb,hx',he']
  dsimp only
  refine ⟨?_, hΓ', ?_, hfirst⟩
  · convert herrors.1 using 1; ring
  · convert hΓ using 1; ring

end GiantVortex.RadialCore
end
