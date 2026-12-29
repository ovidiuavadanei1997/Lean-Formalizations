module

public import GiantVortex.PolynomialRemainderEstimates
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-! Generic calculus for two real components with the Euclidean norm. -/

public section
namespace GiantVortex.EuclideanPair

theorem contDiffAt_pair {f g : ℝ → ℝ} {k : WithTop ℕ∞} {x : ℝ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun t => (WithLp.toLp 2 ![f t, g t] : EuclideanSpace ℝ (Fin 2))) x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

theorem hasDerivAt_pair {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (WithLp.toLp 2 ![f t, g t] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) x := by
  have hp : HasDerivAt (fun t => ![f t, g t]) ![f', g'] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  change HasDerivAt (WithLp.toLp 2 ∘ (fun t => ![f t, g t]))
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap ![f', g']) x
  exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt x hp

theorem norm_pair_le {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 * C := by
  have hn := PolynomialRemainderEstimates.norm_two_le (WithLp.toLp 2 ![a, b])
  change ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖a‖ + ‖b‖ at hn
  simpa only [Real.norm_eq_abs, ← two_mul] using hn.trans (add_le_add ha hb)

end GiantVortex.EuclideanPair
end
