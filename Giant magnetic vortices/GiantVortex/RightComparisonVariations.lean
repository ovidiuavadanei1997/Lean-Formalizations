module

public import GiantVortex.RightComparisonData
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Differentiate the two-parameter equation on the open amplitude disk. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem disk_open : IsOpen disk :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

theorem deriv_direction {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (h : E) :
    HasFDerivAt (fun t => d1 f t h) ((fderiv ℝ (fderiv ℝ f) x).flip h) x := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  simpa only [d1, ContinuousLinearMap.comp_zero, zero_add] using
    hd.clm_apply (hasFDerivAt_const h x (𝕜 := ℝ))

theorem second_direction {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (h k : E) :
    d2 f x h k = fderiv ℝ (fderiv ℝ f) x k h := by
  exact DFunLike.congr_fun (deriv_direction hf h).fderiv k

variable {S : E → F} {L : (ℝ × ℝ) →L[ℝ] E} {V : F →L[ℝ] E}
    {a : ℝ × ℝ} {U : ℝ × ℝ → E}

theorem first_variation (hS : ContDiff ℝ 2 S) (hU : ContDiffOn ℝ 2 U disk)
    (he : ∀ t ∈ disk, U t = L (a+t) + V (S (U t))) {z : ℝ × ℝ} (hz : z ∈ disk)
    (h : ℝ × ℝ) : d1 U z h = L h + V (d1 S (U z) (d1 U z h)) := by
  have hd := ((hU.contDiffAt (disk_open.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have ha := L.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_add a)
  have hv := V.hasFDerivAt.comp z (((hS.differentiable (by norm_num)) (U z)).hasFDerivAt.comp z hd)
  have heq : U =ᶠ[𝓝 z] fun t => L (a+t) + V (S (U t)) :=
    Filter.eventually_of_mem (disk_open.mem_nhds hz) he
  exact DFunLike.congr_fun ((ha.fun_add hv).congr_of_eventuallyEq heq).fderiv h

theorem second_variation (hS : ContDiff ℝ 2 S) (hU : ContDiffOn ℝ 2 U disk)
    (he : ∀ t ∈ disk, U t = L (a+t) + V (S (U t))) {z : ℝ × ℝ} (hz : z ∈ disk)
    (h k : ℝ × ℝ) :
    d2 U z h k = V (d1 S (U z) (d2 U z h k) + d2 S (U z) (d1 U z h) (d1 U z k)) := by
  have hu := hU.contDiffAt (disk_open.mem_nhds hz)
  have hc : ContDiffAt ℝ 2 S (U z) := hS.contDiffAt
  have hD := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hd := (hD.comp z (hu.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
    (deriv_direction hu h)
  have h₁ := (V.hasFDerivAt.comp z hd).const_add (L h)
  have heq : (fun t => d1 U t h) =ᶠ[𝓝 z] fun t => L h + V (d1 S (U t) (d1 U t h)) :=
    Filter.eventually_of_mem (disk_open.mem_nhds hz) fun _ ht => first_variation hS hU he ht h
  conv_rhs => rw [second_direction hc, second_direction hu]
  exact DFunLike.congr_fun (h₁.congr_of_eventuallyEq heq).fderiv k

end GiantVortex.RightTail
end
