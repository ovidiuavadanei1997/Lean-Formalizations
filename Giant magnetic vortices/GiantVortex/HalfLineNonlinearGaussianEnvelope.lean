module

public import GiantVortex.NonlinearSourceGaussianEnvelope
public import GiantVortex.HalfLineNonlinearLeftSources

/-! A single surplus Gaussian envelope for every profile in the original
strong ball, every permitted coupling, and every background with the stated
linear growth. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_nonlinear_gaussian_envelope {K c p B r : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hcut : p+2 ≤ c/2*K^2)
    (hB : 0 ≤ B) (hr : 0 ≤ r) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β : ℝ, |β| ≤ 4 →
      ∀ G : C(Ici K,ℝ), (∀ x, |G x| ≤ B*(1+(x:ℝ))) →
      ∀ φ h : HalfLineC1.Jet K w dw, ‖φ‖+‖h‖ ≤ r → ∀ x : Ici K,
        |scalarSourceMap β G (HalfLineC1.value φ) (HalfLineC1.value h) x| ≤
          A*Real.exp (-(3*c/2)*(x:ℝ)^2) ∧
        |magneticSourceMap G (HalfLineC1.value φ) (HalfLineC1.value h) x| ≤
          A*Real.exp (-(3*c/2)*(x:ℝ)^2) := by
  intro ha w dw
  let A := (8*B+30*(r*(1+K)^p))*r^2*(1+K)^(2*p+1)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A*Real.exp ((3*c/2)*K^2),mul_nonneg hA (Real.exp_pos _).le,?_⟩
  intro β hβ G hG φ h hball x
  have hpoint : ∀ z : HalfLineC1.Jet K w dw, ‖z‖ ≤ r →
      |HalfLineC1.value z x| ≤ r*w x := by
    intro z hz
    have hh : |HalfLineC1.value z x| ≤ ‖z‖*w x := by
      simpa only [Real.norm_eq_abs,w,abs_of_pos (HalfLineGaussian.weight_pos ha c p x),
        mul_comm] using HalfLineC1.norm_value_le z x
    exact hh.trans (mul_le_mul_of_nonneg_right hz (HalfLineGaussian.weight_pos ha c p x).le)
  have hb := nonlinear_gaussian_source_bounds hK hc hcut hr hB hβ x.property (hG x)
    (hpoint φ ((le_add_of_nonneg_right (norm_nonneg h)).trans hball))
    (hpoint h ((le_add_of_nonneg_left (norm_nonneg φ)).trans hball))
  have he : A*Real.exp (-(3*c/2)*((x:ℝ)^2-K^2)) =
      (A*Real.exp ((3*c/2)*K^2))*Real.exp (-(3*c/2)*(x:ℝ)^2) := by
    rw [mul_assoc A,← Real.exp_add]
    congr 2
    ring
  refine ⟨hb.1.trans_eq he,?_⟩
  simpa only [magneticSourceMap_apply,magneticSource,mul_assoc] using hb.2.trans_eq he

end GiantVortex.NonlinearLeft
end
