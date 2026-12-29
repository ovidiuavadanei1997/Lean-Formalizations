module

public import GiantVortex.RightGreenResponse
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The two planar forward Green integrals on the closed exterior ray.
The interior identities come from the growing and decaying exponential modes.
Continuity of the integral jets extends them to the cutoff. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ForwardTailGreen

private theorem extend_right_derivative {K : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici K)) (hg : ContinuousOn g (Ici K))
    (hfg : ∀ y : ℝ, K < y → HasDerivAt f (g y) y) :
    ∀ y ∈ Ici K, HasDerivWithinAt f (g y) (Ici K) y := by
  intro y hy
  rcases eq_or_lt_of_le hy with rfl | h
  · have he : g =ᶠ[𝓝[>] K] deriv f := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hfg s hs).deriv.symm
    exact hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi K)
      (fun s hs => (hfg s hs).differentiableAt.differentiableWithinAt)
      ((hf K self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin
      (Tendsto.congr' he ((hg K self_mem_Ici).mono Ioi_subset_Ici_self))
  · exact (hfg y h).hasDerivWithinAt

/-- The absolutely convergent planar response and its differentiated kernel
give the adjacent derivatives on the whole closed ray. The forcing term in
the second derivative has positive sign. -/
theorem planar_response_jets {q K c M : ℝ} {F : ℝ → ℝ}
    (hq : 0 < q) (hc : 0 < c) (hM : 0 ≤ M) (hF : ContinuousOn F (Ici K))
    (hFb : ∀ s ∈ Ici K, |F s| ≤ M * Real.exp (-(q + c) * s)) :
    let w : ℝ → ℝ := fun y => ∫ s in Ici y, Real.sinh (q * (s - y)) / q * F s
    let w1 : ℝ → ℝ := fun y => ∫ s in Ici y, (-Real.cosh (q * (s - y))) * F s
    ∀ y ∈ Ici K,
      IntegrableOn (fun s => Real.sinh (q * (s - y)) / q * F s) (Ici y) ∧
      IntegrableOn (fun s => (-Real.cosh (q * (s - y))) * F s) (Ici y) ∧
      HasDerivWithinAt w (w1 y) (Ici K) y ∧
      HasDerivWithinAt w1 (q ^ 2 * w y + F y) (Ici K) y := by
  intro w w1
  let v : ℝ → ℝ := fun y => -(∫ s in Ici y, Real.cosh (q * (s - y)) * F s)
  have he : w1 = v := by
    funext y
    simp only [w1, v, neg_mul, integral_neg]
  have hgap : q < q + c := lt_add_of_pos_right _ hc
  obtain ⟨hw, hv, ha⟩ : ContinuousOn w (Ici K) ∧ ContinuousOn v (Ici K) ∧
      ContinuousOn (fun y => q ^ 2 * w y + F y) (Ici K) :=
    RightGreenResponse.right_response_endpoint_jets hq hgap hM hF hFb
  have hd : ∀ y : ℝ, K < y →
      HasDerivAt w (v y) y ∧ HasDerivAt v (q ^ 2 * w y + F y) y :=
    RightGreenResponse.right_response_differential hq hgap hM hF hFb
  intro y hy
  obtain ⟨hiw, hiv, _⟩ := RightGreenResponse.right_response_bounds hq hgap hM hF hFb y hy
  rw [he]
  refine ⟨hiw, ?_, extend_right_derivative hw hv (fun t ht => (hd t ht).1) y hy,
    extend_right_derivative hv ha (fun t ht => (hd t ht).2) y hy⟩
  simp only [neg_mul]
  exact hiv.neg

end GiantVortex.ForwardTailGreen
end
