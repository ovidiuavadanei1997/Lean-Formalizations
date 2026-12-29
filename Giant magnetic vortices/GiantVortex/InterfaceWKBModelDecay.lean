module

public import GiantVortex.InterfaceWKBSymbol
public import GiantVortex.TerminalWKBModelDecay
import GiantVortex.FiniteWeberModelKernelNormalization
import Mathlib.Tactic.Linarith

/-! Positivity and decay of the actual limiting normalization model. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem limiting_model_tendsto_zero (β : Ioo (0 : ℝ) 4) {L : ℝ} (hL : 2 ≤ L) :
    Tendsto (FiniteWeber.model
      (fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))) L (-1) 1) atTop (𝓝 0) := by
  exact TerminalWKB.model_tendsto_zero (sqrt_pos.mpr β.property.1)
    (limiting_momentum_properties β hL).1.continuousOn
    (fun η hη => by
      nlinarith only [((limiting_momentum_properties β hL).2 η hη).2.2.2,
        mul_le_mul_of_nonneg_left (hL.trans hη) (sqrt_nonneg (β : ℝ))])

theorem limiting_model_pos (β : Ioo (0 : ℝ) 4) {L η : ℝ}
    (hL : 2 ≤ L) (hη : η ∈ Ici L) :
    0 < FiniteWeber.model (fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))) L (-1) 1 η := by
  exact FiniteWeberModelKernel.model_pos zero_lt_one
    ((limiting_momentum_properties β hL).2 η hη).1

end GiantVortex.InterfaceWKB
end
