module

public import GiantVortex.EmptyCoreSymbolRatio
public import GiantVortex.ReflectedIntervalJets

/-! Identify the bounded symbol jet with its actual eta derivative. -/

public section
open Set
namespace GiantVortex.EmptyCore

theorem symbol_deriv_ratio (n : ℕ) (hn : 1 ≤ n) {β R K m x : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 1 ≤ K) (hmK : 4 ≤ m * K)
    (hslope : m ≤ (n : ℝ) / R ^ 2) (hx : x ∈ Ico K R) :
    let V := fun t : ℝ => ((n : ℝ) / (R - t) - n * (R - t) / R ^ 2) ^ 2 - β -
      1 / (4 * (R - t) ^ 2)
    let π := fun t : ℝ => Real.sqrt (V t)
    0 < deriv π x ∧ deriv π x / (π x) ^ 2 ≤ (16 / m) / (1 + x) ^ 2 := by
  dsimp only
  have hu := ReflectedIntervalJets.tail_mem hx
  have hV := potential_pos_of_coarse_slope n hβ hm hK hmK hslope hu
  have hd := (potential_hasDerivAt (n : ℝ) R β x hu.1.ne').sqrt hV.ne'
  rw [hd.deriv]
  simpa only [sub_sub_cancel] using symbol_jet_ratio n hn hβ hm hK hmK hslope hu

end GiantVortex.EmptyCore
end
