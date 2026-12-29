module

public import GiantVortex.RightControlEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Transfer the derivative estimate at each fixed cutoff by the C¹
comparison of the four physical trace coordinates. One radius threshold
and the same planar matrix work throughout the amplitude disk. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

variable {T U : ℝ × ℝ → ExteriorC2Space β K} {C R : ℝ}

theorem scaled_derivative_transfer (ht : ContDiffOn ℝ 2 (traceMap T) disk)
    (hu : ContDiffOn ℝ 2 (traceMap U) disk) (hcmp : compared R C U T)
    (hR : 0 < R) (hlarge : 8 * Real.exp (4*(K:ℝ)) * C ≤ R)
    (z : ℝ × ℝ) (hz : z ∈ disk) :
    ‖scaledDerivative U z - scaledDerivative T z‖ ≤ 1/8 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro x hx
  have hn := disk_open.mem_nhds hz
  have he := (difference_derivatives (hu.contDiffAt hn) (ht.contDiffAt hn)).1 x
  have hh : ‖d1 (fun t => traceMap U t - traceMap T t) z x‖ ≤ C / R :=
    ((hcmp.2 z hz).2.2.1 x hx.le).trans (hcmp.2 z hz).1
  rw [he] at hh
  change ‖scaledProjection β K (d1 (traceMap U) z x) -
    scaledProjection β K (d1 (traceMap T) z x)‖ ≤ _
  rw [← map_sub]
  refine (scaledProjection_bound β K _).trans
    ((mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ hR]
  linarith only [hlarge]

theorem radial_oscillation {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hm : planarBounds T M) (ht : ContDiffOn ℝ 2 (traceMap T) disk)
    (hu : ContDiffOn ℝ 2 (traceMap U) disk) (hcmp : compared R C U T)
    (hR : 0 < R) (hlarge : 8 * Real.exp (4*(K:ℝ)) * C ≤ R)
    (z : ℝ × ℝ) (hz : z ∈ disk) :
    ‖scaledDerivative U z - M.toContinuousLinearMap‖ ≤ 1/4 := by
  have h₁ := scaled_derivative_transfer ht hu hcmp hR hlarge z hz
  have h₂ := (hm.2.2.2 z hz).2.1
  have he := norm_add_le (scaledDerivative U z - scaledDerivative T z)
    (scaledDerivative T z - M.toContinuousLinearMap)
  rw [sub_add_sub_cancel] at he
  exact he.trans ((add_le_add h₁ h₂).trans (by norm_num))

theorem planar_control {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hm : planarBounds T M) (ht : ContDiffOn ℝ 2 (traceMap T) disk) :
    parameterControl T :=
  control_of_oscillation hm.2.1 ht fun z hz =>
    (hm.2.2.2 z hz).2.1.trans (by norm_num)

theorem radial_control {M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hm : planarBounds T M) (ht : ContDiffOn ℝ 2 (traceMap T) disk)
    (hu : ContDiffOn ℝ 2 (traceMap U) disk) (hcmp : compared R C U T)
    (hR : 0 < R) (hlarge : 8 * Real.exp (4*(K:ℝ)) * C ≤ R) :
    parameterControl U :=
  control_of_oscillation hm.2.1 hu (radial_oscillation hm ht hu hcmp hR hlarge)

end GiantVortex.RightTail
end
