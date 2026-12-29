module

public import GiantVortex.FiniteNonlinearLeftSources

/-! The finite fixed-point map has the printed quadratic and cubic gains. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem finite_map_sub_bound {K T c p B r β L : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2 * c * K ^ 2)
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hβ : |β| ≤ 4) (hL : 0 ≤ L)
    (G : C(Icc K T, ℝ)) (hG : ∀ x, |G x| ≤ B * (1 + (x : ℝ)))
    (S M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T) (v φ h ψ k : Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Y := IntervalGaussian.sourceNorm ha c p
    let W := (1 + K) ^ p
    (∀ F, X (S F) ≤ L / K * Y F) → (∀ F, X (M F) ≤ L / K * Y F) →
    X φ + X h ≤ r → X ψ + X k ≤ r →
    X ((v + S (scalarSourceMap β G (value φ) (value h))) -
        (v + S (scalarSourceMap β G (value ψ) (value k)))) +
      X (M (magneticSourceMap G (value φ) (value h)) -
        M (magneticSourceMap G (value ψ) (value k))) ≤
      (6 * L * B * W * r / K + 21 * L * W ^ 2 * r ^ 2 / K ^ 2) *
        (X (φ - ψ) + X (h - k)) := by
  intro ha X Y W hS hM hball hball'
  obtain ⟨hs, hm⟩ := finite_source_sub_bounds hK hc hcut hB hr hβ G hG φ h ψ k hball hball'
  rw [add_sub_add_left_eq_sub, ← map_sub, ← map_sub]
  exact (add_le_add ((hS _).trans (mul_le_mul_of_nonneg_left hs (div_nonneg hL (zero_le_one.trans hK))))
    ((hM _).trans (mul_le_mul_of_nonneg_left hm (div_nonneg hL (zero_le_one.trans hK))))).trans_eq
      (by dsimp only [W, X]; ring)

end GiantVortex.NonlinearLeft
end
