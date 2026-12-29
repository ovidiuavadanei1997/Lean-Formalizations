module

public import GiantVortex.RadialFrobeniusUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Endpoint normalization of every regular competitor, including its first jet. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem normalized_branch_classification (n : ℕ) (hn : 1 ≤ n) (a b : ℝ)
    {L c : ℝ} (hL : 0 < L) (f fp : ℝ → ℝ)
    (hf : ∀ u ∈ Ioc 0 L, HasDerivWithinAt f (fp u) (Ioc 0 L) u)
    (hfp : ∀ u ∈ Ioc 0 L, HasDerivWithinAt fp
      ((((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2) * f u) (Ioc 0 L) u)
    (hvalue : Tendsto (fun u => f u / u ^ ((n : ℝ) + 1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hnorm : f L = 1) :
    ∀ u ∈ Ioc 0 L,
      f u = branch n a b u / branch n a b L ∧
        fp u = deriv (branch n a b) u / branch n a b L := by
  have hs := branch_classification n hn a b hL f fp hf hfp hvalue
  have hunit : c * branch n a b L = 1 := (hs L ⟨hL, le_rfl⟩).1.symm.trans hnorm
  have hne : branch n a b L ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hunit
    exact zero_ne_one hunit
  have hc : c = 1 / branch n a b L := (eq_div_iff hne).mpr hunit
  intro u hu
  constructor
  · rw [(hs u hu).1, hc, one_div_mul_eq_div]
  · rw [(hs u hu).2, hc, one_div_mul_eq_div]

theorem normalized_branch_origin_limit (n : ℕ) (a b L : ℝ) :
    Tendsto (fun u : ℝ =>
      (branch n a b u / branch n a b L) / u ^ ((n : ℝ) + 1 / 2))
      (𝓝[>] 0) (𝓝 (1 / branch n a b L)) := by
  have ht := (branch_frobenius_limit n a b).div_const (branch n a b L)
  convert ht using 1
  funext u
  exact div_right_comm _ _ _

end GiantVortex.RadialFrobenius
end
