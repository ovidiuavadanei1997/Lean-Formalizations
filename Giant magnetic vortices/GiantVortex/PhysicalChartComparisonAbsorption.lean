module

public import GiantVortex.FiniteComparisonNormContraction
public import GiantVortex.IntervalWeightedNormAlgebra
import Mathlib.Tactic.Linarith

/-! Absorb the nonlinear difference of the original two pairs after the
endpoint corrections have been separated in the linear Green identity. -/

public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

theorem corrected_pair_norm_bound {K T c p B ε β L : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p ≤ 2*c*K^2)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hβ : |β| ≤ 4) (hL : 0 ≤ L)
    (hlarge : 3*(6*L*B*ε+21*L*ε^2) ≤ K)
    (G : C(Icc K T, ℝ)) (hG : ∀ x, |G x| ≤ B*(1+(x:ℝ)))
    (S M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (φ H ψ k PS PG : Jet K T) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Y := IntervalGaussian.sourceNorm ha c p
    (∀ F, X (S F) ≤ L/K*Y F) → (∀ F, X (M F) ≤ L/K*Y F) →
    X φ+X H ≤ ε*(1+K)^(-p) → X ψ+X k ≤ ε*(1+K)^(-p) →
    φ-ψ = PS+S (scalarSourceMap β G (value φ) (value H)-
      scalarSourceMap β G (value ψ) (value k)) →
    H-k = PG+M (magneticSourceMap G (value φ) (value H)-
      magneticSourceMap G (value ψ) (value k)) →
    X (φ-ψ)+X (H-k) ≤ (3/2:ℝ)*(X PS+X PG) := by
  intro ha X Y hS hM hball hball' hs hm
  have hlip := finite_comparison_contraction (p := p) (q := p) hK hc le_rfl hcut hB hε hβ hL hlarge G hG S M hS hM 0 φ H ψ k hball hball'
  simp only [zero_add, ← map_sub] at hlip
  have hsbound : X (φ-ψ) ≤ X PS + X (S (scalarSourceMap β G (value φ) (value H)-scalarSourceMap β G (value ψ) (value k))) := (congrArg X hs).trans_le (IntervalC1.jetNorm_add_le _ _ _ _ _ _)
  have hmbound : X (H-k) ≤ X PG + X (M (magneticSourceMap G (value φ) (value H)-magneticSourceMap G (value ψ) (value k))) := (congrArg X hm).trans_le (IntervalC1.jetNorm_add_le _ _ _ _ _ _)
  linarith only [hlip, hsbound, hmbound]

end GiantVortex.NonlinearLeft
end
