module

public import GiantVortex.ScalarRiccatiCalculus

/-! The same Riccati error equation in the inward radial coordinate. -/

public section
namespace GiantVortex.ScalarRiccati

theorem positive_log_derivative {f fp : ℝ → ℝ} {u V : ℝ}
    (hf : HasDerivAt f (fp u) u) (hfp : HasDerivAt fp (V * f u) u) (hne : f u ≠ 0) :
    HasDerivAt (fun t => fp t / f t) (V - (fp u / f u) ^ 2) u := by
  have h := hfp.div hf hne
  simp only [Pi.div_def] at h
  convert h using 1
  field_simp

theorem radial_error_equation {f fp π : ℝ → ℝ} {u V πp : ℝ}
    (hf : HasDerivAt f (fp u) u) (hfp : HasDerivAt fp (V * f u) u) (hne : f u ≠ 0)
    (hπ : HasDerivAt π πp u) (hπsq : π u ^ 2 = V) :
    HasDerivAt (fun t => fp t / f t - π t)
      (-2 * π u * (fp u / f u - π u) - (fp u / f u - π u) ^ 2 - πp) u := by
  convert (positive_log_derivative hf hfp hne).sub hπ using 1
  rw [← hπsq]
  ring

end GiantVortex.ScalarRiccati
end
