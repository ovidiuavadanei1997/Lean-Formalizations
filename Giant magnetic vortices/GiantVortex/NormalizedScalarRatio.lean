module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized ratio identity obtained by integrating logarithmic slopes. -/

public section
open Set MeasureTheory
namespace GiantVortex

theorem normalized_ratio_eq_exp_integral {f fp g gp : ℝ → ℝ} {K η : ℝ}
    (hKη : K ≤ η) (hfK : f K = 1) (hgK : g K = 1)
    (hf : ∀ t ∈ Icc K η, 0 < f t) (hg : ∀ t ∈ Icc K η, 0 < g t)
    (hfC : ContinuousOn f (Icc K η)) (hgC : ContinuousOn g (Icc K η))
    (hfd : ∀ t ∈ Ioo K η, HasDerivAt f (fp t) t)
    (hgd : ∀ t ∈ Ioo K η, HasDerivAt g (gp t) t)
    (hΔ : ContinuousOn (fun t => -fp t / f t - -gp t / g t) (Icc K η)) :
    f η / g η = Real.exp (-(∫ t in K..η, -fp t / f t - -gp t / g t)) := by
  have hd : ∀ t ∈ Ioo K η, HasDerivAt (fun s => Real.log (f s) - Real.log (g s))
      (-(-fp t / f t - -gp t / g t)) t := by
    intro t ht
    convert ((hfd t ht).log (hf t ⟨ht.1.le, ht.2.le⟩).ne').sub ((hgd t ht).log (hg t ⟨ht.1.le, ht.2.le⟩).ne') using 1
    ring
  have hc : ContinuousOn (fun s => Real.log (f s) - Real.log (g s)) (Icc K η) :=
    (hfC.log (fun t ht => (hf t ht).ne')).sub (hgC.log (fun t ht => (hg t ht).ne'))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hKη hc
    hd (hΔ.neg.intervalIntegrable_of_Icc hKη)
  rw [intervalIntegral.integral_neg, hfK, hgK, Real.log_one, sub_self, sub_zero] at hi
  rw [hi, Real.exp_sub, Real.exp_log (hf η ⟨hKη, le_rfl⟩),
    Real.exp_log (hg η ⟨hKη, le_rfl⟩)]

end GiantVortex
end
