module

public import GiantVortex.ReflectedZeroExtensionPrimitive
public import GiantVortex.ReflectedZeroExtensionLp
public import GiantVortex.IntervalAbsolutelyContinuous
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Absolute continuity across the zero-extension endpoint from a zero trace. -/

public section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GiantVortex.IntervalCalculus

theorem absolutelyContinuous_reflected_zero_extension {f d : ℝ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hd : ∀ x ∈ Ioc 0 R, HasDerivAt f (d x) x)
    (hi : MemLp d 2 (volume.restrict (Icc 0 R)))
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    AbsolutelyContinuousOnInterval (fun η => if η < R then f (R - η) else 0) 0 M := by
  have hD : MemLp (fun η => if η < R then -d (R - η) else 0) 2
      (volume.restrict (Icc 0 M)) := memLp_reflected_zero_extension_Icc hi.neg
  have hDi := (intervalIntegrable_iff_integrableOn_Icc_of_le hM.le).mpr
    (hD.integrable (by norm_num))
  have hA := absolutelyContinuousOnInterval_integral hDi (c := 0) left_mem_uIcc
  apply (contDiffOn_const.absolutelyContinuousOnInterval.fun_add hA).congr
    (f := fun η => f R + ∫ t in (0 : ℝ)..η, if t < R then -d (R - t) else 0)
  intro η hη
  simp only [integral_reflected_zero_extension_deriv hR
    ((uIcc_of_le hM.le) ▸ hη).1 hd
    (IntegrableOn.mono_set (hi.integrable (by norm_num)) Ioc_subset_Icc_self) hzero,
    ← add_sub_assoc, add_sub_cancel_left]

end GiantVortex.IntervalCalculus
end
