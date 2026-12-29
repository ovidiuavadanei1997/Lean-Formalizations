module

public import GiantVortex.RealCurveCompactness
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-! Finite exceptional curves preserve the Ascoli data supplied eventually on
 each compact interval. No differential equation or compactness is assumed. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RealCurveCompactness

theorem ascoli_data_of_eventual_local_bounds
    {E : Type*} [NormedAddCommGroup E] (f : ℕ → C(ℝ, E))
    (hlocal : ∀ T : ℝ, 0 ≤ T → ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n →
        (∀ x ∈ Icc (-T) T, ‖f n x‖ ≤ B) ∧
        ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T,
          ‖f n y - f n x‖ ≤ B * ‖y - x‖) :
    Equicontinuous (fun n => (f n : ℝ → E)) ∧
      ∀ x : ℝ, ∃ M : ℝ, ∀ n : ℕ, ‖f n x‖ ≤ M := by
  constructor
  · intro x0
    let T : ℝ := |x0| + 1
    have hT : 0 ≤ T := by dsimp [T]; positivity
    obtain ⟨B,hB,N,hN⟩ := hlocal T hT
    have hx0 : x0 ∈ Icc (-T) T := abs_le.mp (by dsimp [T]; linarith only [le_refl |x0|])
    let μ : ℝ → ℝ := fun y => (∑ j ∈ Finset.range N, dist (f j x0) (f j y)) + B * dist y x0
    have hμC : Continuous μ :=
      (continuous_finsetSum _ fun j _ => continuous_const.dist (f j).continuous).add
        (continuous_const.mul (continuous_id.dist continuous_const))
    have hμ : Tendsto μ (𝓝 x0) (𝓝 0) := by
      simpa only [μ, dist_self, Finset.sum_const_zero, mul_zero, add_zero] using hμC.tendsto x0
    apply Metric.equicontinuousAt_of_continuity_modulus μ hμ (fun n => (f n : ℝ → E))
    filter_upwards [Metric.ball_mem_nhds x0 (by norm_num : (0 : ℝ) < 1)] with y hy
    have hy_dist : |y - x0| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hy_abs : |y| ≤ T := by
      have htri : |y| ≤ |y - x0| + |x0| := by simpa only [sub_add_cancel] using abs_add_le (y - x0) x0
      dsimp only [T]
      linarith only [htri, hy_dist]
    have hyT : y ∈ Icc (-T) T := abs_le.mp hy_abs
    intro n
    by_cases hn : n < N
    · have hs : dist (f n x0) (f n y) ≤ ∑ j ∈ Finset.range N, dist (f j x0) (f j y) :=
        Finset.single_le_sum (fun j _ => (dist_nonneg : 0 ≤ dist (f j x0) (f j y))) (Finset.mem_range.mpr hn)
      exact hs.trans (le_add_of_nonneg_right (mul_nonneg hB dist_nonneg))
    · have hlip := (hN n (le_of_not_gt hn)).2 x0 hx0 y hyT
      have hd : dist (f n x0) (f n y) ≤ B * dist y x0 := by
        simpa only [dist_eq_norm, norm_sub_rev] using hlip
      exact hd.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => dist_nonneg))
  · intro x
    obtain ⟨B,hB,N,hN⟩ := hlocal |x| (abs_nonneg x)
    have hx : x ∈ Icc (-|x|) |x| := ⟨neg_abs_le x,le_abs_self x⟩
    refine ⟨B + ∑ j ∈ Finset.range N, ‖f j x‖, fun n => ?_⟩
    by_cases hn : n < N
    · exact (Finset.single_le_sum (fun j _ => norm_nonneg (f j x))
        (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_left hB)
    · exact ((hN n (le_of_not_gt hn)).1 x hx).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => norm_nonneg (f j x)))

theorem exists_strictMono_tendstoUniformlyOn_Icc_of_eventual_local_bounds
    (f : ℕ → C(ℝ, Fin 4 → ℝ))
    (hlocal : ∀ T : ℝ, 0 ≤ T → ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n →
        (∀ x ∈ Icc (-T) T, ‖f n x‖ ≤ B) ∧
        ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T,
          ‖f n y - f n x‖ ≤ B * ‖y - x‖) :
    ∃ g : C(ℝ, Fin 4 → ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ T : ℝ, TendstoUniformlyOn
        (fun n => (f (φ n) : ℝ → Fin 4 → ℝ)) (g : ℝ → Fin 4 → ℝ)
        atTop (Icc (-T) T) := by
  obtain ⟨heq,hbound⟩ := ascoli_data_of_eventual_local_bounds f hlocal
  exact exists_strictMono_tendstoUniformlyOn_Icc f heq hbound

end GiantVortex.RealCurveCompactness
end
