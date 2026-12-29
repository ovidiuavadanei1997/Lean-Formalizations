module

public import GiantVortex.FiniteIntegralChartRegularity
public import GiantVortex.FiniteComparisonNormContraction

/-! Quantitative source estimates imply finite-window C¹ regularity on the phase interval. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft
open IntervalC1

set_option backward.isDefEq.respectTransparency false in
theorem exists_contDiffOn_finite_chart_of_bounds {K T c p B BG β L ε : ℝ}
    (hK : 1 ≤ K) (hKT : K ≤ T) (hc : 0 < c) (hcut : p ≤ 2*c*K^2)
    (hBG : 0 ≤ BG) (hβ : |β| ≤ 4) (hε : 0 < ε) (hL : 0 ≤ L)
    (hlarge : 3*(6*L*BG*ε+21*L*ε^2) ≤ K)
    (G : C(Icc K T, ℝ)) (hG : ∀ x, |G x| ≤ BG*(1+(x:ℝ)))
    (v : Jet K T) (S M : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T) {s : Set ℝ}
    (hphase : ∀ C ∈ s, |C| * (4+2*B) ≤ ε/3) :
    let ha : -1 < K := by linarith only [hK]
    let X := IntervalGaussian.jetNorm ha c p
    let Y := IntervalGaussian.sourceNorm ha c p
    let State := WithLp 1 (Jet K T × Jet K T)
    let Eqn := fun C (z : State) =>
      z.fst = C • v + S (scalarSourceMap β G (value z.fst) (value z.snd)) ∧
      z.snd = M (magneticSourceMap G (value z.fst) (value z.snd))
    X v ≤ (4+2*B)*(1+K)^(-p) →
    (∀ F, X (S F) ≤ L/K*Y F) → (∀ F, X (M F) ≤ L/K*Y F) →
    ∃ Z : ℝ → State, ContDiffOn ℝ 1 Z s ∧ ∀ C ∈ s,
      X (Z C).fst + X (Z C).snd ≤ (ε*(1+K)^(-p))/2 ∧ Eqn C (Z C) ∧
      ∀ z : State, X z.fst + X z.snd ≤ ε*(1+K)^(-p) → Eqn C z → z = Z C := by
  intro ha X Y State Eqn hv hS hM
  apply exists_contDiffOn_finite_integral_fixedPoints hKT ha
    (show 0 < ε*(1+K)^(-p) from mul_pos hε (by positivity))
    (div_nonneg hL (zero_le_one.trans hK)) G v S M hS hM
  · intro C hC
    calc
      X (C • v) = |C| * X v := jetNorm_smul _ _ _ _ C v
      _ ≤ |C| * ((4+2*B)*(1+K)^(-p)) := mul_le_mul_of_nonneg_left hv (abs_nonneg C)
      _ = (|C| * (4+2*B))*(1+K)^(-p) := by ring
      _ ≤ (ε/3)*(1+K)^(-p) := mul_le_mul_of_nonneg_right (hphase C hC) (by positivity)
      _ = (ε*(1+K)^(-p))/3 := by ring
  · exact fun C _ φ h ψ k => finite_comparison_contraction hK hc le_rfl hcut
      hBG hε.le hβ hL hlarge G hG S M hS hM (C • v) φ h ψ k

end GiantVortex.NonlinearLeft
end
