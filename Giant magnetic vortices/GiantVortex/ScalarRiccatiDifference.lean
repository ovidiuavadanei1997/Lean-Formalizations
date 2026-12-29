module

public import GiantVortex.ScalarRiccatiCalculus
import Mathlib.Tactic.Ring

/-! The exact linear difference equation for two logarithmic slopes. -/

public section
namespace GiantVortex

theorem riccati_difference_hasDerivAt {f fp g gp : ℝ → ℝ} {V W x : ℝ}
    (hf : HasDerivAt f (fp x) x) (hfp : HasDerivAt fp (V * f x) x)
    (hg : HasDerivAt g (gp x) x) (hgp : HasDerivAt gp (W * g x) x)
    (hf0 : f x ≠ 0) (hg0 : g x ≠ 0) :
    HasDerivAt (fun t => -fp t / f t - (-gp t / g t))
      (((-fp x / f x) + (-gp x / g x)) *
        ((-fp x / f x) - (-gp x / g x)) - (V - W)) x := by
  have hh := (ScalarRiccati.negative_log_derivative hf hfp hf0).sub
    (ScalarRiccati.negative_log_derivative hg hgp hg0)
  convert hh using 1
  ring

end GiantVortex
end
