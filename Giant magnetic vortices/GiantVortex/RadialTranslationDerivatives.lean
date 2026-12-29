module

public import GiantVortex.RadialTranslationCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! Actual first and second derivatives after translation and reciprocal weighting.
The only regularity premise is C² on the positive ray. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialTranslationCalculus

theorem contDiffAt_translate {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {R y : ℝ} (hy : 0 < R + y) : ContDiffAt ℝ 2 (fun t => f (R + t)) y :=
  (hf.contDiffAt (Ioi_mem_nhds hy)).comp y (contDiffAt_const.add contDiffAt_id)

theorem contDiffAt_weighted_translate {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {n R y : ℝ} (hy : 0 < R + y) :
    ContDiffAt ℝ 2 (fun t => n / (R + t) * f (R + t)) y :=
  (contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (ne_of_gt hy)).mul
    (contDiffAt_translate hf hy)

private theorem positive_hasDerivAt {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {r : ℝ} (hr : 0 < r) : HasDerivAt f (deriv f r) r :=
  ((hf.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt

private theorem positive_deriv_hasDerivAt {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {r : ℝ} (hr : 0 < r) : HasDerivAt (deriv f) (deriv (deriv f) r) r := by
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ((hd.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt

theorem deriv_translate {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {R y : ℝ} (hy : 0 < R + y) : deriv (fun t => f (R + t)) y = deriv f (R + y) :=
  (hasDerivAt_translate (positive_hasDerivAt hf hy)).deriv

theorem deriv_weighted_translate {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {n R y : ℝ} (hy : 0 < R + y) :
    deriv (fun t => n / (R + t) * f (R + t)) y =
      n / (R + y) * deriv f (R + y) - n / (R + y) ^ 2 * f (R + y) :=
  (hasDerivAt_weighted_translate (positive_hasDerivAt hf hy) (ne_of_gt hy)).deriv

theorem deriv_deriv_translate {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {R y : ℝ} (hy : 0 < R + y) :
    deriv (deriv (fun t => f (R + t))) y = deriv (deriv f) (R + y) := by
  have hp : ∀ᶠ t in 𝓝 y, 0 < R + t :=
    (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds hy)
  apply HasDerivAt.deriv
  apply (hasDerivAt_translate (positive_deriv_hasDerivAt hf hy)).congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  exact deriv_translate hf ht

theorem deriv_deriv_weighted_translate {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {n R y : ℝ} (hy : 0 < R + y) :
    deriv (deriv (fun t => n / (R + t) * f (R + t))) y =
      n / (R + y) * deriv (deriv f) (R + y) -
        2 * n / (R + y) ^ 2 * deriv f (R + y) +
        2 * n / (R + y) ^ 3 * f (R + y) := by
  have hp : ∀ᶠ t in 𝓝 y, 0 < R + t :=
    (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds hy)
  apply HasDerivAt.deriv
  apply (hasDerivAt_weighted_translate_first (positive_hasDerivAt hf hy)
    (positive_deriv_hasDerivAt hf hy) rfl (ne_of_gt hy)).congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  exact deriv_weighted_translate hf ht

end GiantVortex.RadialTranslationCalculus
end
