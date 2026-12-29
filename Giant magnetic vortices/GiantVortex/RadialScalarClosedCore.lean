module

public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-! Closing the scalar estimate using a genuine derivative on the physical ray. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem scalar_closed_core_bound_of_right_jet
    {f : ℝ → ℝ} {R M T : ℝ}
    (hf0 : f 0 = 0) (hj : HasDerivWithinAt f 0 (Ici 0) 0)
    (hT : 0 ≤ T)
    (hpos : ∀ u ∈ Ioc (0 : ℝ) (R - M),
      f u + |deriv f u| / (1 + R - u) ≤ T) :
    ∀ u ∈ Icc (0 : ℝ) (R - M),
      f u + |derivWithin f (Ici 0) u| / (1 + R - u) ≤ T := by
  have hd0 : derivWithin f (Ici 0) 0 = 0 := hj.derivWithin (uniqueDiffWithinAt_Ici 0)
  intro u hu
  by_cases hu0 : u = 0
  simpa only [hu0, hf0, hd0, abs_zero, zero_div, zero_add] using hT
  have huPos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds huPos)]
  exact hpos u ⟨huPos, hu.2⟩

end GiantVortex.RadialCore
end
