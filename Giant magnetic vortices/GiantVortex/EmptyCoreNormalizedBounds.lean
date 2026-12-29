module

public import GiantVortex.EmptyCoreUniformRiccati
public import GiantVortex.ReflectedNormalizedJetUniqueness
public import GiantVortex.ScalarGaussianDecayRatio

/-! Transfer the uniform logarithmic estimates and Gaussian ratio to the K-normalized maps. -/

public section
open Set
namespace GiantVortex.EmptyCore
open RadialFrobenius

theorem normalized_log_bounds (n : ℕ) (hn : 1 ≤ n) {β R K m : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 4 ≤ K) (hmK : 4 ≤ m * K)
    (hKR : K < R) (hslope : m ≤ (n : ℝ) / R ^ 2) :
    let a := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4
    let b := (n : ℝ) ^ 2 / (4 * R ^ 4)
    let D := normalizedValueMap n a b K R
    let E := normalizedJetMap n a b K R
    ∀ x : Ico K R,
      let π := Real.sqrt (((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - β -
        1 / (4 * (R - x) ^ 2))
      0 < D x ∧ (m / 4) * (1 + (x : ℝ)) ≤ -E x / D x ∧
        0 ≤ (-E x / D x) - π ∧
        (-E x / D x) - π ≤ ((16 / m) / (1 + (x : ℝ)) ^ 2) * π := by
  dsimp only
  have hK1 : 1 ≤ K := by linarith only [hK]
  have hB := branch_empty_core_positive n hβ hm hK1 hmK hKR hslope
  have hL := (hB (R - K) ⟨sub_pos.mpr hKR, le_rfl⟩).1
  intro x
  have hvalue : 0 < normalizedValueMap n
      (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4)) K R x :=
    div_pos (hB (R - x) (ReflectedIntervalJets.tail_mem x.property)).1 hL
  refine ⟨hvalue, ?_⟩
  rw [normalized_log_slope n _ _ K R x hL.ne']
  exact uniform_radial_log_bounds n hn hβ hm hK hmK hslope x x.property

theorem normalized_gaussian_ratio (n : ℕ) (hn : 1 ≤ n) {β R K m : ℝ}
    (hβ : β ≤ 4) (hm : 0 < m) (hK : 4 ≤ K) (hmK : 4 ≤ m * K)
    (hKR : K < R) (hslope : m ≤ (n : ℝ) / R ^ 2) :
    let a := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4
    let b := (n : ℝ) ^ 2 / (4 * R ^ 4)
    let D := normalizedValueMap n a b K R
    ∀ x y : Ico K R, (x : ℝ) ≤ (y : ℝ) →
      D y / D x ≤ Real.exp (-(m / 8) * ((y : ℝ) ^ 2 - (x : ℝ) ^ 2)) := by
  dsimp only
  let a := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4
  let b := (n : ℝ) ^ 2 / (4 * R ^ 4)
  let F := fun t => branch n a b (R - t) / branch n a b (R - K)
  let G := fun t => -deriv (branch n a b) (R - t) / branch n a b (R - K)
  have hb := normalized_log_bounds n hn hβ hm hK hmK hKR hslope
  have hratio := ScalarGaussianDecay.ratio_le_of_log_slope (f := F) (fp := G) (c := m / 8)
    (fun x hx => ReflectedNormalizedJets.first (branch_hasDerivAt n a b (sub_pos.mpr hx.2)))
    (fun x hx => (hb ⟨x, hx⟩).1)
    (fun x hx => by
      have hl := (hb ⟨x, hx⟩).2.1
      change (m / 4) * (1 + x) ≤ -G x / F x at hl
      linarith only [hl, hm])
  intro x y hxy
  exact hratio x x.property y y.property hxy

end GiantVortex.EmptyCore
end
