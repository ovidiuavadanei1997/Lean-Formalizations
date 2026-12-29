module

public import GiantVortex.CoarseLPScalarVOC
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic closed-ray FTC consequences of an exponentially decaying derivative.
The limit and the absolute convergence are conclusions, never inputs. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.RightTailDerivativeLimit

/-- A continuous scalar on a closed ray with an exponential envelope is
absolutely integrable on that ray. -/
theorem integrableOn_of_exp_bound {Y k D : ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (hD : 0 ≤ D) (hg : ContinuousOn g (Ici Y))
    (hb : ∀ y ∈ Ici Y, |g y| ≤ D * Real.exp (-k * y)) :
    IntegrableOn g (Ici Y) := by
  have hi : IntegrableOn (fun y : ℝ => D * Real.exp (-k * y)) (Ici Y) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (a := -k) (by linarith) Y)).const_mul D
  change Integrable g (volume.restrict (Ici Y))
  apply (show Integrable _ _ from hi).mono (hg.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg hD (Real.exp_pos _).le)] using hb y hy

/-- The integral of an exponentially bounded scalar has the same exact tail
rate, including at the supplied endpoint. -/
theorem abs_integral_Ici_le {Y k D y : ℝ} {g : ℝ → ℝ}
    (hk : 0 < k) (hD : 0 ≤ D) (hg : ContinuousOn g (Ici Y))
    (hb : ∀ s ∈ Ici Y, |g s| ≤ D * Real.exp (-k * s)) (hy : Y ≤ y) :
    |∫ s : ℝ in Ici y, g s| ≤ D * Real.exp (-k * y) / k := by
  have hi := (integrableOn_of_exp_bound hk hD hg hb).mono_set (Ici_subset_Ici.mpr hy)
  have hdom : IntegrableOn (fun s : ℝ => D * Real.exp (-k * s)) (Ici y) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (a := -k) (by linarith) y)).const_mul D
  calc
    |∫ s : ℝ in Ici y, g s| = ‖∫ s : ℝ in Ici y, g s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s : ℝ in Ici y, ‖g s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ in Ici y, D * Real.exp (-k * s) :=
      setIntegral_mono_on hi.norm hdom measurableSet_Ici
        (fun s hs => by simpa only [Real.norm_eq_abs] using hb s (hy.trans hs))
    _ = D * Real.exp (-k * y) / k := by
      rw [integral_const_mul, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi (by linarith : -k < 0)]
      simp only [neg_div_neg_eq]
      ring

/-- Exponential derivative decay produces an actual finite limit and the
quantitative remainder at the original decay rate. -/
theorem exists_limit_of_derivative_exp_bound {Y k D : ℝ} {u g : ℝ → ℝ}
    (hk : 0 < k) (hD : 0 ≤ D) (hu : ContinuousOn u (Ici Y))
    (hg : ContinuousOn g (Ici Y))
    (hd : ∀ y : ℝ, Y < y → HasDerivAt u (g y) y)
    (hb : ∀ y ∈ Ici Y, |g y| ≤ D * Real.exp (-k * y)) :
    ∃ A : ℝ, Tendsto u atTop (𝓝 A) ∧
      ∀ y : ℝ, Y ≤ y → |u y - A| ≤ D * Real.exp (-k * y) / k := by
  have hi := integrableOn_of_exp_bound hk hD hg hb
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun y hy => hd y hy) (hi.mono_set Ioi_subset_Ici_self)
  refine ⟨limUnder atTop u, hl, ?_⟩
  intro y hy
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto ((hu.mono (Ici_subset_Ici.mpr hy)) y le_rfl)
    (fun s hs => hd s (hy.trans_lt hs))
    (hi.mono_set (Ioi_subset_Ici_iff.mpr hy)) hl
  rw [← integral_Ici_eq_integral_Ioi] at hFTC
  rw [← abs_sub_comm, ← hFTC]
  exact abs_integral_Ici_le hk hD hg hb hy

end GiantVortex.RightTailDerivativeLimit

end
