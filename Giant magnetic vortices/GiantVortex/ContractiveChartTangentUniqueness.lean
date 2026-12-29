module

public import GiantVortex.AffineChartDerivativeEquation

/-! A supplied amplitude derivative is the unique solution of the
linearized fixed-point equation, without a ball restriction on tangent vectors. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem chart_derivative_eq_linearized_solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {C r : ℝ} (hC : C ∈ s) (hs : UniqueDiffWithinAt ℝ s C)
    (v : E) (Q : E → E) (Z : ℝ → E) (D u : E)
    (hD : HasDerivWithinAt Z D s C)
    (A : E →L[ℝ] E) (hQ : HasFDerivAt Q A (Z C))
    (hfix : ∀ t ∈ s, t • v+Q (Z t) = Z t) (hinterior : ‖Z C‖ < r)
    (hlip : ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖Q z-Q w‖ ≤ (1/3:ℝ)*‖z-w‖)
    (hu : u = v+A u) : D = u := by
  have hlinear := affine_chart_derivative_equation hC hs v Q Z D hD A hQ hfix
  have hball : {w : E | ‖w‖ < r} ∈ 𝓝 (Z C) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hinterior
  have hA : ‖A‖ ≤ 1/3 := hQ.le_of_lip' (by norm_num) (by
    filter_upwards [hball] with w hw
    exact hlip w (Z C) hw.le hinterior.le)
  have hdiff : D-u = A (D-u) := by
    calc
      D-u = (v+A D)-(v+A u) := congrArg₂ (·-·) hlinear hu
      _ = A (D-u) := by rw [map_sub]; abel
  have hnorm := (A.le_opNorm (D-u)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [← hdiff] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hnorm,norm_nonneg (D-u)]))

end GiantVortex.NonlinearLeft
end
