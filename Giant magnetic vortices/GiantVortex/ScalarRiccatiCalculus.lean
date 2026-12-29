module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The logarithmic-derivative and error equations for a nonzero classical scalar solution. -/

public section
namespace GiantVortex.ScalarRiccati

theorem negative_log_derivative {f fp : ℝ → ℝ} {x V : ℝ}
    (hf : HasDerivAt f (fp x) x) (hfp : HasDerivAt fp (V * f x) x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => -fp t / f t) ((-fp x / f x) ^ 2 - V) x := by
  have h := hfp.neg.div hf hne
  simp only [Pi.neg_apply, Pi.neg_def] at h
  convert h using 1
  field_simp
  ring

theorem error_equation {f fp π : ℝ → ℝ} {x V πp : ℝ}
    (hf : HasDerivAt f (fp x) x) (hfp : HasDerivAt fp (V * f x) x) (hne : f x ≠ 0)
    (hπ : HasDerivAt π πp x) (hπsq : π x ^ 2 = V) :
    HasDerivAt (fun t => -fp t / f t - π t)
      (2 * π x * (-fp x / f x - π x) + (-fp x / f x - π x) ^ 2 - πp) x := by
  convert (negative_log_derivative hf hfp hne).sub hπ using 1
  rw [← hπsq]
  ring

end GiantVortex.ScalarRiccati
end
