module

public import GiantVortex.InterfaceNonlinearRemainder

/-! The manuscript's small-ball estimate with an L², rather than H², difference factor. -/

noncomputable section
public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.InterfaceRemainder
open IntervalH2Analysis PolynomialRemainderEstimates
local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {a b : ℝ}

/-- Supremum control of the coefficients leaves the difference in L². -/
theorem norm_toLp_sub_le (hab : a < b) (β : P) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x : Icc a b,
      bound β ((interfaceOrbit β).1 x) ((interfaceOrbit β).2 x) (traceConstant a b) ≤ B)
    (u v : IntervalH2 E a b) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖toLp hab β u - toLp hab β v‖ ≤
      (B * traceConstant a b) * (‖u‖ + ‖v‖) * ‖component 0 (u - v)‖ := by
  rw [map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (toLp hab β u) (toLp hab β v),
    coeFn_toLp hab β u, coeFn_toLp hab β v,
    Lp.coeFn_sub (component 0 u) (component 0 v),
    represents_representative hab 0 u, represents_representative hab 0 v,
    ae_restrict_mem measurableSet_Icc] with x hq hqu hqv hd hue hve hx
  have hue' : component 0 u x = representative hab 0 u ⟨x, hx⟩ := hue hx
  have hve' : component 0 v x = representative hab 0 v ⟨x, hx⟩ := hve hx
  simp only [Pi.sub_apply] at hq hd
  rw [hq, hqu hx, hqv hx, hd, hue', hve', eq_polynomial, eq_polynomial]
  have ht := traceConstant_nonneg hab
  have hut := norm_representative_apply_le hab 0 u ⟨x, hx⟩
  have hvt := norm_representative_apply_le hab 0 v ⟨x, hx⟩
  have hut' : ‖representative hab 0 u ⟨x, hx⟩‖ ≤ traceConstant a b :=
    hut.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu ht)
  have hvt' : ‖representative hab 0 v ⟨x, hx⟩‖ ≤ traceConstant a b :=
    hvt.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv ht)
  have hp := norm_polynomial_sub_le (β : ℝ) ((interfaceOrbit β).1 x) ((interfaceOrbit β).2 x)
    (representative hab 0 u ⟨x, hx⟩) (representative hab 0 v ⟨x, hx⟩) hut' hvt'
  apply hp.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ B * (‖representative hab 0 u ⟨x, hx⟩‖ + ‖representative hab 0 v ⟨x, hx⟩‖) :=
      mul_le_mul_of_nonneg_right (hb ⟨x, hx⟩) (by positivity)
    _ ≤ B * (traceConstant a b * ‖u‖ + traceConstant a b * ‖v‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hut hvt) hB
    _ = _ := by ring

/-- One constant works for all parameters in a fixed compact set and all fields in the unit ball.
The final norm is exactly the L² norm of the value difference. -/
theorem exists_uniform_lipschitz (J : Set P) (hJ : IsCompact J) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : J, ∀ u v : IntervalH2 E a b,
      ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖toLp hab β.val u - toLp hab β.val v‖ ≤
        C * (‖u‖ + ‖v‖) * ‖component 0 (u - v)‖ := by
  obtain ⟨B, hB, hb⟩ := exists_uniform_bound J hJ a b (traceConstant a b)
  refine ⟨B * (traceConstant a b + 1), mul_pos hB (by linarith only [traceConstant_nonneg hab]), ?_⟩
  intro β u v hu hv
  exact (norm_toLp_sub_le hab β.val hB.le (hb β) u v hu hv).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith only [hB.le]) (by positivity)) (norm_nonneg _))

/-- The same constant gives both the sharp mixed quadratic bound and the H²-square bound. -/
theorem exists_uniform_quadratic (J : Set P) (hJ : IsCompact J) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : J, ∀ u : IntervalH2 E a b, ‖u‖ ≤ 1 →
      ‖toLp hab β.val u‖ ≤ C * ‖u‖ * ‖component 0 u‖ ∧
      ‖toLp hab β.val u‖ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := exists_uniform_lipschitz J hJ hab
  refine ⟨C, hC, ?_⟩
  intro β u hu
  have h := hc β u 0 hu (by simp)
  simp only [toLp_zero, sub_zero, norm_zero, add_zero] at h
  refine ⟨h, h.trans ?_⟩
  calc
    _ ≤ C * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_component_le u 0) (by positivity)
    _ = _ := by ring

end GiantVortex.InterfaceRemainder
end
