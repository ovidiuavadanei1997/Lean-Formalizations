module

public import GiantVortex.EmptyCoreRadialSymbol
public import GiantVortex.FrobeniusRiccatiEndpoint

/-! Both scaled endpoint limits for the same actual empty-core coefficients. -/

public section
open Filter
open scoped Topology
namespace GiantVortex.EmptyCore
open RadialFrobenius

theorem radial_symbol_scaled_limit (n : ℕ) (hn : 1 ≤ n) (R β : ℝ) (hR : R ≠ 0) :
    Tendsto (fun u : ℝ => u * Real.sqrt
      (((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.sqrt ((n : ℝ) ^ 2 - 1 / 4))) := by
  have ht := ScaledSingularLimit.tendsto_of_correction
    (SingularSqrt.correction_tendsto (indicial_square_pos n hn)
      (4 * (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4))
      (4 * ((n : ℝ) ^ 2 / (4 * R ^ 4))))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [potential_specialization n R β u hR hu.ne']

theorem radial_error_scaled_limit (n : ℕ) (hn : 1 ≤ n) (R β : ℝ) (hR : R ≠ 0) :
    let B := branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))
    Tendsto (fun u : ℝ => u * (deriv B u / B u - Real.sqrt
      (((n : ℝ) / u - n * u / R ^ 2) ^ 2 - β - 1 / (4 * u ^ 2))))
      (𝓝[>] 0) (𝓝 ((n : ℝ) + 1 / 2 - Real.sqrt ((n : ℝ) ^ 2 - 1 / 4))) := by
  dsimp only
  apply (scaled_log_error_tendsto n hn
    (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [potential_specialization n R β u hR hu.ne']

end GiantVortex.EmptyCore
end
