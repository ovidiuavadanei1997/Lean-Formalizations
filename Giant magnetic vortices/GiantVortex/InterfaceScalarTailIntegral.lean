module

public import GiantVortex.InterfaceScalarGraphGaussian
public import GiantVortex.ScalarGaussianTailIntegral
import Mathlib.Tactic.Linarith

/-! Actual canonical scalar graph membership and uniform infinite left-tail integrals. -/

public section
open Set MeasureTheory
namespace GiantVortex.InterfaceScalarTail

theorem exists_uniform_scalar_tail_integral_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 < D ∧ ∀ β : J, ∀ L : ℝ, 1 ≤ L →
      let F : ℝ → ℝ := fun η => (1 + η ^ 2) * (interfaceOrbit β.1).1 (-η)
      let F₂ : ℝ → ℝ := fun η => deriv (deriv (interfaceOrbit β.1).1) (-η)
      MemLp F 2 (volume.restrict (Ioi L)) ∧
        MemLp F₂ 2 (volume.restrict (Ioi L)) ∧
        (∫ η in Ioi L, F η ^ 2 + F₂ η ^ 2) ≤ D * Real.exp (-c * L ^ 2) := by
  obtain ⟨c, hc, C, hC, hpoint⟩ := exists_uniform_scalar_graph_gaussian J hJ
  have hD : 0 ≤ 32 * C ^ 2 * ∫ x in Ici (1 : ℝ), x ^ 4 * Real.exp (-c * x ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C))
      (RadialCore.gaussian_moment_nonneg 4 c zero_le_one)
  refine ⟨c, hc,
    1 + 32 * C ^ 2 * ∫ x in Ici (1 : ℝ), x ^ 4 * Real.exp (-c * x ^ 2),
    by linarith only [hD], ?_⟩
  intro β L hL F F₂
  have hsol : InterfaceSolution β.1 (interfaceOrbit β.1) :=
    ((interfaceOrbit_characterization β.1).1 _).mpr rfl
  have hFc : Continuous F := (continuous_const.add (continuous_id.pow 2)).mul
    (hsol.1.continuous.comp continuous_neg)
  have hF₂c : Continuous F₂ := by
    simpa only [F₂, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
      Function.comp_def] using (hsol.1.continuous_iteratedDeriv 2 le_rfl).comp continuous_neg
  have hF : MemLp F 2 (volume.restrict (Ioi L)) :=
    IntervalCalculus.memLp_two_of_scalar_gaussian_bound measurableSet_Ioi Ioi_subset_Ici_self
      hL hC.le hc hFc.aestronglyMeasurable (fun η hη => (hpoint β η (hL.trans hη.le)).1)
  have hF₂ : MemLp F₂ 2 (volume.restrict (Ioi L)) :=
    IntervalCalculus.memLp_two_of_scalar_gaussian_bound measurableSet_Ioi Ioi_subset_Ici_self
      hL hC.le hc hF₂c.aestronglyMeasurable (fun η hη => (hpoint β η (hL.trans hη.le)).2)
  exact ⟨hF, hF₂,
    (IntervalCalculus.scalar_gaussian_pair_integral_le measurableSet_Ioi Ioi_subset_Ici_self
      hL hC.le hc hF hF₂ (fun η hη => hpoint β η (hL.trans hη.le))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)⟩

end GiantVortex.InterfaceScalarTail
end
