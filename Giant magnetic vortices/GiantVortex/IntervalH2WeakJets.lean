module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.Holder

/-! # The closed L² weak-derivative graph on a finite interval

Three L² classes store a function and its two distributional derivatives.
Compact tests lie strictly inside the interval; no trace condition is imposed.
-/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The ambient three-component L² space uses the sum-of-squares norm. -/
abbrev Jet (a b : ℝ) := PiLp 2 (fun _ : Fin 3 => Lp F 2 (volume.restrict (Icc a b)))

variable {F} {a b : ℝ}

/-- Pairing with a fixed scalar L² function is a bounded linear map. -/
def pairing (φ : ℝ → ℝ) (hφ : MemLp φ 2 (volume.restrict (Icc a b))) :
    Lp F 2 (volume.restrict (Icc a b)) →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing _ 2 2 (hφ.toLp φ)

/-- The pairing is the actual integral on the interval. -/
theorem pairing_apply (φ : ℝ → ℝ) (hφ : MemLp φ 2 (volume.restrict (Icc a b)))
    (f : Lp F 2 (volume.restrict (Icc a b))) :
    pairing φ hφ f = ∫ t in Icc a b, φ t • f t := by
  exact (ContinuousLinearMap.lpPairing_eq_integral _ _ _).trans
    (integral_congr_ae ((MemLp.coeFn_toLp hφ).mono
      (fun t ht => congrArg (fun c : ℝ => c • f t) ht)))

/-- The distributional derivative defect is continuous and linear in the three L² classes. -/
def weakDefect (i : Fin 2) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : Jet F a b →L[ℝ] F :=
  (pairing φ (hφ.continuous.memLp_of_hasCompactSupport hc)).comp (PiLp.proj 2 _ i.succ) +
    (pairing (deriv φ) ((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv)).comp
      (PiLp.proj 2 _ i.castSucc)

/-- All interior test identities, with no endpoint conditions. -/
def jetSubmodule (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) : Submodule ℝ (Jet F a b) :=
  ⨅ (i : Fin 2) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (_hs : tsupport φ ⊆ Ioo a b), (weakDefect i φ hφ hc).ker

/-- Membership is exactly the two weak-derivative identities on interior tests. -/
theorem mem_jetSubmodule_iff (z : Jet F a b) : z ∈ jetSubmodule F a b ↔
    ∀ (i : Fin 2) (φ : ℝ → ℝ) (_hφ : ContDiff ℝ ∞ φ) (_hc : HasCompactSupport φ),
      tsupport φ ⊆ Ioo a b →
      (∫ t in Icc a b, φ t • z i.succ t) =
        -(∫ t in Icc a b, deriv φ t • z i.castSucc t) := by
  simp only [jetSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, weakDefect,
    add_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    pairing_apply, add_eq_zero_iff_eq_neg]

/-- The weak-derivative graph is closed, because every test defect is continuous. -/
theorem isClosed_jetSubmodule : IsClosed (jetSubmodule F a b : Set (Jet F a b)) := by
  simp only [jetSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hc => isClosed_iInter fun _hs => (weakDefect i φ hφ hc).isClosed_ker

end GiantVortex.IntervalH2Analysis
end
