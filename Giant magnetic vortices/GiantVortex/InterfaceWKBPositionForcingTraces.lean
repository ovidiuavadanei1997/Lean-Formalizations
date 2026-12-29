module

public import GiantVortex.InterfaceWKBSymbol
public import GiantVortex.TerminalWKBModelMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual zero traces of a normalized limiting branch and its scalar forcing.
The affine interface normalization and genuine model moments give the traces. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem normalized_position_and_forcing_tendsto_zero (β : Ioo (0 : ℝ) 4)
    {L : ℝ} (hL : 2 ≤ L) (u : ℝ → ℝ)
    (hu : Tendsto (fun η => u η / FiniteWeber.model
      (fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))) L (-1) 1 η) atTop (𝓝 1)) :
    Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun η => ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ) +
        (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2) * u η) atTop (𝓝 0) := by
  have hm (n : ℕ) : Tendsto (fun η => η ^ n * u η) atTop (𝓝 0) :=
    TerminalWKB.normalized_solution_moment_tendsto_zero (sqrt_pos.mpr β.property.1)
      (limiting_momentum_properties β hL).1.continuousOn
      (fun η hη => by
        nlinarith only [((limiting_momentum_properties β hL).2 η hη).2.2.2,
          mul_le_mul_of_nonneg_left (hL.trans hη) (sqrt_nonneg (β : ℝ))]) hu n
  have hu0 : Tendsto u atTop (𝓝 0) := by simpa only [pow_zero, one_mul] using hm 0
  have hu1 : Tendsto (fun η => η * u η) atTop (𝓝 0) := by simpa only [pow_one] using hm 1
  have hU : InterfaceSolution β (interfaceOrbit β) := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hphi : Tendsto (fun η => (interfaceOrbit β).1 (-η)) atTop (𝓝 0) :=
    hU.2.2.2.2.1.comp tendsto_neg_atTop_atBot
  let k := sqrt (β : ℝ)
  let g := fun η => (interfaceOrbit β).2 (-η) - k * η
  have hg : Tendsto g atTop (𝓝 0) :=
    (hU.2.2.2.2.2.1.comp tendsto_neg_atTop_atBot).congr
      (fun η => by dsimp only [g, k, Function.comp_def]; ring)
  have hgamma : Tendsto (fun η => (interfaceOrbit β).2 (-η) ^ 2 * u η) atTop (𝓝 0) := by
    have ht : Tendsto (fun η => k ^ 2 * (η ^ 2 * u η) +
        (2 * k) * (g η * (η * u η)) + g η ^ 2 * u η) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, zero_add, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        (((hm 2).const_mul (k ^ 2)).add ((hg.mul hu1).const_mul (2 * k))).add ((hg.pow 2).mul hu0)
    exact ht.congr (fun η => by dsimp only [g]; ring)
  have hrest : Tendsto (fun η => (β : ℝ) * ((interfaceOrbit β).1 (-η) ^ 2 * u η - u η))
      atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, sub_zero, mul_zero] using
      (((hphi.pow 2).mul hu0).sub hu0).const_mul (β : ℝ)
  exact ⟨hu0, (show Tendsto (fun η => (interfaceOrbit β).2 (-η) ^ 2 * u η +
      (β : ℝ) * ((interfaceOrbit β).1 (-η) ^ 2 * u η - u η)) atTop (𝓝 0) by
    simpa only [zero_add] using hgamma.add hrest).congr (fun η => by ring)⟩

end GiantVortex.InterfaceWKB
end
