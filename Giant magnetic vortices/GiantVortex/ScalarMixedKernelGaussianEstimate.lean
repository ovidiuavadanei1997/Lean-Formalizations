module

public import GiantVortex.ScalarGaussianKernelBounds
public import GiantVortex.ScalarMixedKernelJetIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Gaussian envelopes for the literal reduction-of-order mixed kernels. -/

public section
open Set
namespace GiantVortex.ScalarMixedKernelGaussianEstimate
open ScalarReductionOfOrder ScalarMixedKernelIntegral

/-- The literal value kernel inherits the ordered companion envelope on both branches. -/
theorem kernel_gaussian_bound {d : ℝ → ℝ} {K T A c x s : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ t ∈ Icc K T, 0 < d t)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-(2 * c) * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) (hs : s ∈ Icc K T) :
    |kernel d (companion d K) x s| ≤
      (A ^ 3 / (2 * c)) / (1 + min x s) * Real.exp (-(2 * c) * |x ^ 2 - s ^ 2|) := by
  by_cases hxs : x ≤ s
  · rw [kernel, ite_eq_left hxs, abs_mul, abs_neg,
      abs_of_nonneg (companion_nonneg hx.1 (hdpos x hx).le), abs_of_pos (hdpos s hs),
      min_eq_left hxs, abs_sub_comm (x ^ 2) (s ^ 2),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith only [hK, hx.1]) hxs 2))]
    simpa only [div_mul_eq_div_div] using
      (companion_gaussian_bound hK (by positivity : 0 < 2 * c) hdc hdpos hratio hx hs hxs)
  · rw [kernel, ite_eq_right hxs, abs_mul, abs_neg, abs_of_pos (hdpos x hx),
      abs_of_nonneg (companion_nonneg hs.1 (hdpos s hs).le), min_eq_right (not_le.mp hxs).le,
      abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (by linarith only [hK, hs.1]) (not_le.mp hxs).le 2)),
      mul_comm (d x) (companion d K s)]
    simpa only [div_mul_eq_div_div] using
      (companion_gaussian_bound hK (by positivity : 0 < 2 * c) hdc hdpos hratio hs hx (not_le.mp hxs).le)

/-- The literal first-jet kernel uses the companion trace at equality. -/
theorem jetKernel_gaussian_bound {d dp : ℝ → ℝ} {K T A B c x s : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ t ∈ Icc K T, 0 < d t)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-(2 * c) * (v ^ 2 - u ^ 2)))
    (hjet : ∀ t ∈ Icc K T, |dp t| ≤ B * (1 + t) * d t)
    (hx : x ∈ Icc K T) (hs : s ∈ Icc K T) :
    |jetKernel d dp (companion d K) (companionJet d dp K) x s| / (1 + x) ≤
      (B * A ^ 3 / (2 * c) + (B * A ^ 2 / (2 * c) + 1) * A) /
        (1 + min x s) * Real.exp (-(2 * c) * |x ^ 2 - s ^ 2|) := by
  by_cases hxs : x ≤ s
  · rw [jetKernel, ite_eq_left hxs, abs_mul, abs_neg, abs_of_pos (hdpos s hs),
      min_eq_left hxs, abs_sub_comm (x ^ 2) (s ^ 2),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith only [hK, hx.1]) hxs 2))]
    exact (companionJet_gaussian_bound hK (by positivity : 0 < 2 * c) hB hdc hdpos hratio hx hs hxs
      (hjet x hx)).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (by linarith only [hK, hx.1] : 0 ≤ 1 + x)) (Real.exp_nonneg _))
  · rw [jetKernel, ite_eq_right hxs, abs_mul, abs_neg,
      abs_of_nonneg (companion_nonneg hs.1 (hdpos s hs).le), min_eq_right (not_le.mp hxs).le,
      abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (by linarith only [hK, hs.1]) (not_le.mp hxs).le 2))]
    have hbase : |dp x| * companion d K s / (1 + x) ≤
        (B * A ^ 3 / (2 * c)) / (1 + s) * Real.exp (-(2 * c) * (x ^ 2 - s ^ 2)) := by
      simpa only [div_mul_eq_div_div, mul_div_assoc, mul_assoc] using
        (solutionJet_companion_gaussian_bound hK (by positivity : 0 < 2 * c) hB hdc hdpos hratio
          hs hx (not_le.mp hxs).le (hjet x hx))
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by linarith only [hK, hs.1] : 0 ≤ 1 + s)) (Real.exp_nonneg _))

/-- The companion first-jet trace bound includes the diagonal x = s. -/
theorem left_trace_gaussian_bound {d dp : ℝ → ℝ} {K T A B c x s : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ t ∈ Icc K T, 0 < d t)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-(2 * c) * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) (hs : s ∈ Icc K T) (hxs : x ≤ s)
    (hjet : |dp x| ≤ B * (1 + x) * d x) :
    |-companionJet d dp K x * d s| / (1 + x) ≤
      ((B * A ^ 2 / (2 * c) + 1) * A) / (1 + x) *
        Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)) := by
  rw [abs_mul, abs_neg, abs_of_pos (hdpos s hs)]
  exact companionJet_gaussian_bound hK (by positivity : 0 < 2 * c) hB hdc hdpos hratio hx hs hxs hjet

/-- The solution first-jet trace is separately bounded even at s = x. -/
theorem right_trace_gaussian_bound {d dp : ℝ → ℝ} {K T A B c x s : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ t ∈ Icc K T, 0 < d t)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-(2 * c) * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) (hs : s ∈ Icc K T) (hsx : s ≤ x)
    (hjet : |dp x| ≤ B * (1 + x) * d x) :
    |-dp x * companion d K s| / (1 + x) ≤
      (B * A ^ 3 / (2 * c)) / (1 + s) * Real.exp (-(2 * c) * (x ^ 2 - s ^ 2)) := by
  rw [abs_mul, abs_neg, abs_of_nonneg (companion_nonneg hs.1 (hdpos s hs).le)]
  simpa only [div_mul_eq_div_div, mul_div_assoc, mul_assoc] using
    (solutionJet_companion_gaussian_bound hK (by positivity : 0 < 2 * c) hB hdc hdpos hratio hs hx hsx hjet)

/-- The right-minus-left first-jet trace jump is +1; no diagonal derivative is asserted. -/
theorem trace_jump (d dp : ℝ → ℝ) (K : ℝ) {x : ℝ} (hne : d x ≠ 0) :
    -dp x * companion d K x - (-companionJet d dp K x * d x) = 1 := by
  linear_combination -(companion_wronskian d dp K hne)

/-- One explicit nonnegative constant controls both literal kernels and both diagonal traces. -/
theorem gaussian_envelopes {d dp : ℝ → ℝ} {K T A B c : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ t ∈ Icc K T, 0 < d t)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-(2 * c) * (v ^ 2 - u ^ 2)))
    (hjet : ∀ t ∈ Icc K T, |dp t| ≤ B * (1 + t) * d t) :
    let C := A ^ 3 / (2 * c) + B * A ^ 3 / (2 * c) + (B * A ^ 2 / (2 * c) + 1) * A
    0 ≤ C ∧
    (∀ x ∈ Icc K T, ∀ s ∈ Icc K T,
      |kernel d (companion d K) x s| ≤
        C / (1 + min x s) * Real.exp (-(2 * c) * |x ^ 2 - s ^ 2|)) ∧
    (∀ x ∈ Icc K T, ∀ s ∈ Icc K T, x ≤ s →
      |-companionJet d dp K x * d s| / (1 + x) ≤
        C / (1 + min x s) * Real.exp (-(2 * c) * |x ^ 2 - s ^ 2|)) ∧
    (∀ x ∈ Icc K T, ∀ s ∈ Icc K T, s ≤ x →
      |-dp x * companion d K s| / (1 + x) ≤
        C / (1 + min x s) * Real.exp (-(2 * c) * |x ^ 2 - s ^ 2|)) ∧
    (∀ x ∈ Icc K T, ∀ s ∈ Icc K T,
      |jetKernel d dp (companion d K) (companionJet d dp K) x s| / (1 + x) ≤
        C / (1 + min x s) * Real.exp (-(2 * c) * |x ^ 2 - s ^ 2|)) ∧
    (∀ x ∈ Icc K T, -dp x * companion d K x - (-companionJet d dp K x * d x) = 1) := by
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_, ?_, fun x hx => trace_jump d dp K (hdpos x hx).ne'⟩
  · exact fun x hx s hs => (kernel_gaussian_bound hK hc hdc hdpos hratio hx hs).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_right (by positivity : 0 ≤ B * A ^ 3 / (2 * c))).trans
          (le_add_of_nonneg_right (by positivity)))
        (by linarith only [hK, le_min hx.1 hs.1] : 0 ≤ 1 + min x s)) (Real.exp_nonneg _))
  · intro x hx s hs hxs
    rw [min_eq_left hxs, abs_sub_comm (x ^ 2) (s ^ 2),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith only [hK, hx.1]) hxs 2))]
    exact (left_trace_gaussian_bound hK hc hB hdc hdpos hratio hx hs hxs (hjet x hx)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (by positivity))
        (by linarith only [hK, hx.1] : 0 ≤ 1 + x)) (Real.exp_nonneg _))
  · intro x hx s hs hsx
    rw [min_eq_right hsx,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith only [hK, hs.1]) hsx 2))]
    exact (right_trace_gaussian_bound hK hc hB hdc hdpos hratio hx hs hsx (hjet x hx)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left (by positivity : 0 ≤ A ^ 3 / (2 * c))).trans
          (le_add_of_nonneg_right (by positivity)))
        (by linarith only [hK, hs.1] : 0 ≤ 1 + s)) (Real.exp_nonneg _))
  · exact fun x hx s hs => (jetKernel_gaussian_bound hK hc hA hB hdc hdpos hratio hjet hx hs).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (add_le_add (le_add_of_nonneg_left (by positivity : 0 ≤ A ^ 3 / (2 * c)))
          (le_refl ((B * A ^ 2 / (2 * c) + 1) * A)))
        (by linarith only [hK, le_min hx.1 hs.1] : 0 ≤ 1 + min x s)) (Real.exp_nonneg _))

end GiantVortex.ScalarMixedKernelGaussianEstimate
end
