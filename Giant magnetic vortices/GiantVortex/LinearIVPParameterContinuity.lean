/-
Copyright (c) 2026 Ovidiu-Neculai Avadanei. All rights reserved.
-/
module

public import GiantVortex.LinearIVPPerturbation
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform parameter continuity for actual linear ODE paths on a finite interval.
The proof derives all uniform bounds from joint continuity of the coefficients
and continuity of one reference trajectory, then applies the general Grönwall
perturbation estimate. -/

public section

open Set Filter
open scoped Topology NNReal

namespace GiantVortex.LinearIVP

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual linear ODE solutions with the same initial value depend continuously
on the parameter, uniformly on a fixed compact time interval. No local
compactness of the parameter space or completeness of the state space is needed. -/
theorem tendstoUniformlyOn_linear_paths_of_same_initial
    {A : P → ℝ → E →L[ℝ] E} {f : P → ℝ → E}
    {a b : ℝ} {z₀ : E}
    (hA : ContinuousOn A.uncurry (univ ×ˢ Icc a b))
    (hf : ∀ p, ContinuousOn (f p) (Icc a b))
    (hdf : ∀ p, ∀ t ∈ Ico a b,
      HasDerivWithinAt (f p) (A p t (f p t)) (Ici t) t)
    (hinit : ∀ p, f p a = z₀) (p₀ : P) :
    TendstoUniformlyOn f (f p₀) (𝓝 p₀) (Icc a b) := by
  have hA₀ : ContinuousOn (A p₀) (Icc a b) :=
    hA.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ p₀, ht⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA₀
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf p₀)
  let L : ℝ≥0 := ⟨max C 0 + 1, add_nonneg (le_max_right C 0) zero_le_one⟩
  let M : ℝ≥0 := ⟨max D 0, le_max_right D 0⟩
  have hclose (r : ℝ) (hr : 0 < r) :
      ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc a b, ‖A p t - A p₀ t‖ < r :=
    let ⟨v, hv, hvA⟩ := isCompact_Icc.mem_uniformity_of_prod hA (mem_univ p₀)
      (Metric.dist_mem_uniformity hr)
    Filter.mem_of_superset (show v ∈ 𝓝 p₀ from nhdsWithin_univ p₀ ▸ hv)
      (fun p hp t ht => (dist_eq_norm (A p t) (A p₀ t)) ▸ hvA p hp t ht)
  refine Metric.tendstoUniformlyOn_iff.2 (fun ε hε => ?_)
  have hc : Continuous (fun r : ℝ => gronwallBound 0 L (r * M) (b - a)) :=
    (gronwallBound_continuous_ε 0 L (b - a)).comp
      (continuous_id.mul continuous_const)
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, gronwallBound 0 L (r * M) (b - a) < ε :=
    (hc.tendsto 0).eventually
      (Iio_mem_nhds (by simpa only [zero_mul, gronwallBound_ε0_δ0] using hε))
  obtain ⟨r, hr, hgr⟩ := (Filter.Eventually.and self_mem_nhdsWithin
    (hsmall.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ gronwallBound 0 L (r * M) (b - a) < ε).exists
  filter_upwards [hclose 1 zero_lt_one, hclose r hr] with p hp₁ hpr
  have hAp : ∀ t ∈ Ico a b, ‖A p t‖ ≤ (L : ℝ) :=
    fun t ht => (norm_le_norm_sub_add (A p t) (A p₀ t)).trans
      ((add_le_add (hp₁ t ⟨ht.1, ht.2.le⟩).le
        ((hC t ⟨ht.1, ht.2.le⟩).trans (le_max_left C 0))).trans_eq
          (add_comm 1 (max C 0)))
  have hcomp := norm_sub_le_gronwallBound_of_linear_paths
    (δ := 0) (L := L) (ε := ⟨r, hr.le⟩) (M := M)
    (hf p) (hf p₀) (hdf p) (hdf p₀)
    (by simp only [hinit p, hinit p₀, sub_self, norm_zero, le_refl])
    hAp (fun t ht => (hpr t ⟨ht.1, ht.2.le⟩).le)
    (fun t ht => (hD t ⟨ht.1, ht.2.le⟩).trans (le_max_left D 0))
  exact fun t ht => calc
    dist (f p₀ t) (f p t) = ‖f p t - f p₀ t‖ :=
      (dist_comm (f p₀ t) (f p t)).trans (dist_eq_norm (f p t) (f p₀ t))
    _ ≤ gronwallBound 0 L (r * M) (t - a) := hcomp t ht
    _ ≤ gronwallBound 0 L (r * M) (b - a) :=
      gronwallBound_mono (le_refl 0) (mul_nonneg hr.le M.property) L.property
        (sub_le_sub_right ht.2 a)
    _ < ε := hgr

end GiantVortex.LinearIVP

end
