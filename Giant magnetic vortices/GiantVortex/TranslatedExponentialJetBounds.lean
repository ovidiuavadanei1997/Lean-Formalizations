module

public import GiantVortex.RadialTranslationDerivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Translation and forward shifts preserve a common exponential C² bound. -/

public section
open Set
namespace GiantVortex

/-- A common radial C² envelope gives weighted bounds in every later translated ray. -/
theorem translated_exponential_jet_bound {f : ℝ → ℝ} {R K₀ rate A : ℝ}
    (ha : 0 < R + K₀) (hr : 0 ≤ rate) (hA : 0 ≤ A)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hb : ∀ u ∈ Ici (R + K₀),
      |f u| ≤ A * Real.exp (-rate * (u - (R + K₀))) ∧
      |deriv f u| ≤ A * Real.exp (-rate * (u - (R + K₀))) ∧
      |deriv (deriv f) u| ≤ A * Real.exp (-rate * (u - (R + K₀)))) :
    ∀ K ≥ K₀, ∀ y ≥ K, ∀ j : ℕ, j ≤ 2 →
      Real.exp (rate * (y - K)) * |iteratedDeriv j (fun t => f (R + t)) y| ≤ A := by
  intro K hK y hy j hj
  have hbase : K₀ ≤ y := hK.trans hy
  have hu : R + K₀ ≤ R + y := add_le_add le_rfl hbase
  have hjet : |iteratedDeriv j (fun t => f (R + t)) y| ≤
      A * Real.exp (-rate * ((R + y) - (R + K₀))) := by
    interval_cases j
    · simpa only [iteratedDeriv_zero] using (hb (R + y) hu).1
    · simpa only [iteratedDeriv_one,
        RadialTranslationCalculus.deriv_translate hf (ha.trans_le hu)] using
        (hb (R + y) hu).2.1
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero,
        RadialTranslationCalculus.deriv_deriv_translate hf (ha.trans_le hu)] using
        (hb (R + y) hu).2.2
  have hweight : Real.exp (rate * (y - K)) *
      Real.exp (-rate * ((R + y) - (R + K₀))) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    calc
      rate * (y - K) + -rate * ((R + y) - (R + K₀)) = rate * (K₀ - K) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hK)
  calc
    Real.exp (rate * (y - K)) * |iteratedDeriv j (fun t => f (R + t)) y| ≤
        Real.exp (rate * (y - K)) *
          (A * Real.exp (-rate * ((R + y) - (R + K₀)))) :=
      mul_le_mul_of_nonneg_left hjet (Real.exp_pos _).le
    _ = A * (Real.exp (rate * (y - K)) *
        Real.exp (-rate * ((R + y) - (R + K₀)))) := by ring
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hweight hA
    _ = A := mul_one A

end GiantVortex
end
