/-
Copyright (c) 2026 Ovidiu-Neculai Avadanei. All rights reserved.
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-! Uniform lower bounds for compact continuous families of injective linear
maps. The argument is positivity on the compact product with the unit sphere,
followed by homogeneity. This is ordinary generic infrastructure; consumers
must prove continuity and injectivity for their actual family. -/

public section

namespace GiantVortex.CompactLinearLowerBound

variable {P E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous compact family of injective continuous linear maps has a
single positive lower bound. The parameter space may be empty. -/
theorem exists_pos_uniform_lower_bound
    (T : P → E →L[ℝ] F) (hT : Continuous T)
    (hinj : ∀ p : P, Function.Injective (T p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : P) (z : E), c * ‖z‖ ≤ ‖T p z‖ := by
  have hs : IsCompact ((Set.univ : Set P) ×ˢ Metric.sphere (0 : E) 1) :=
    isCompact_univ.prod (isCompact_sphere (0 : E) 1)
  have hcont : Continuous (fun pz : P × E => ‖T pz.1 pz.2‖) :=
    ((hT.comp continuous_fst).clm_apply continuous_snd).norm
  have hpos : ∀ pz ∈ (Set.univ : Set P) ×ˢ Metric.sphere (0 : E) 1,
      0 < ‖T pz.1 pz.2‖ :=
    fun pz hpz => norm_pos_iff.mpr (fun hz =>
      one_ne_zero ((mem_sphere_zero_iff_norm.mp hpz.2).symm.trans
        ((congrArg norm ((hinj pz.1) (hz.trans (map_zero (T pz.1)).symm))).trans
          norm_zero)))
  obtain ⟨c, hc, hcLower⟩ := hs.exists_forall_le' hcont.continuousOn hpos
  refine ⟨c, hc, fun p z => ?_⟩
  by_cases hz : z ≠ 0
  · have hw : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 :=
      (norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg z)) z).trans
        (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz))
    have hunit : c ≤ ‖T p ((‖z‖⁻¹ : ℝ) • z)‖ :=
      hcLower (p, (‖z‖⁻¹ : ℝ) • z) ⟨Set.mem_univ p, mem_sphere_zero_iff_norm.mpr hw⟩
    have hscale : (‖z‖ : ℝ) • ((‖z‖⁻¹ : ℝ) • z) = z :=
      (smul_smul ‖z‖ ‖z‖⁻¹ z).trans
        ((congrArg (fun r : ℝ => r • z) (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz))).trans
          (one_smul ℝ z))
    have hnorm : ‖z‖ * ‖T p ((‖z‖⁻¹ : ℝ) • z)‖ = ‖T p z‖ :=
      (norm_smul_of_nonneg (norm_nonneg z) _).symm.trans
        (congrArg norm ((map_smul (T p) ‖z‖ ((‖z‖⁻¹ : ℝ) • z)).symm.trans
          (congrArg (T p) hscale)))
    exact (mul_le_mul_of_nonneg_right hunit (norm_nonneg z)).trans_eq
      ((mul_comm _ _).trans hnorm)
  · simp only [not_not.mp hz, norm_zero, mul_zero, map_zero, le_refl]

end GiantVortex.CompactLinearLowerBound

end
