module

public import GiantVortex.IntervalOperatorLimits
public import GiantVortex.IntervalTraceLimits
public import GiantVortex.ContinuousSubspaceLimits
public import GiantVortex.LinearSubspaceDistance
public import GiantVortex.NormalizedCounterexamples
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! Compactness and contradiction for interval operators with continuously framed endpoint conditions.
This is conditional analytic infrastructure; physical consumers must prove the kernel and frame hypotheses. -/

noncomputable section
public section
open MeasureTheory Set Filter Topology Metric
namespace GiantVortex.IntervalH2Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => EuclideanSpace ℝ (Fin 4)
variable {P : Type*} [MetricSpace P] [CompactSpace P] {a b : ℝ} {m n : ℕ}

/-- The printed normalized-sequence argument, with all its physical inputs exposed for consumers. -/
theorem exists_uniform_interval_estimate (hab : a < b)
    (Q : P → C(Icc a b, E →L[ℝ] E)) (hQ : Continuous Q)
    (L : P → (Fin m → ℝ) →L[ℝ] Z) (hL : Continuous L) (hinjL : ∀ p, Function.Injective (L p))
    (R : P → (Fin n → ℝ) →L[ℝ] Z) (hR : Continuous R) (hinjR : ∀ p, Function.Injective (R p))
    (hkernel : ∀ p u, secondOrderOperator hab (Q p) u = 0 →
      euclideanTrace hab ⟨a, le_rfl, hab.le⟩ u ∈ range (L p) →
      euclideanTrace hab ⟨b, hab.le, le_rfl⟩ u ∈ range (R p) → u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p u, ‖u‖ ≤ C * (‖secondOrderOperator hab (Q p) u‖ +
      infDist (euclideanTrace hab ⟨a, le_rfl, hab.le⟩ u) (range (L p)) +
      infDist (euclideanTrace hab ⟨b, hab.le, le_rfl⟩ u) (range (R p))) := by
  by_contra hfail
  let r : P → IntervalH2 E a b → ℝ := fun p u => ‖secondOrderOperator hab (Q p) u‖ +
    infDist (euclideanTrace hab ⟨a, le_rfl, hab.le⟩ u) (range (L p)) +
    infDist (euclideanTrace hab ⟨b, hab.le, le_rfl⟩ u) (range (R p))
  have hrnonneg (p) (u) : 0 ≤ r p u :=
    add_nonneg (add_nonneg (norm_nonneg _) infDist_nonneg) infDist_nonneg
  have hrsmul (p) (c : ℝ) (hc : 0 < c) (u) : r p (c • u) = c * r p u := by
    dsimp only [r]
    simp only [map_smul, norm_smul_of_nonneg hc.le,
      ContinuousSubspaces.infDist_range_smul (L p) c hc,
      ContinuousSubspaces.infDist_range_smul (R p) c hc]
    ring
  obtain ⟨p, u, hu⟩ := Coercivity.exists_unit_countersequence r hrnonneg hrsmul hfail
  have hr : Tendsto (fun j => r (p j) (u j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => hrnonneg _ _) (fun j => (hu j).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p₀, _hp₀, φ, hφ, hp⟩ := isCompact_univ.tendsto_subseq (fun j => mem_univ (p j))
  obtain ⟨v, _hv, ψ, hψ, hw, h0, h1⟩ := exists_weak_h2_strong_c1_subsequence hab
    (u ∘ φ) 1 (fun j => (hu (φ j)).1.le)
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hpθ : Tendsto (p ∘ θ) atTop (𝓝 p₀) := hp.comp hψ.tendsto_atTop
  have hrθ : Tendsto (fun j => r (p (θ j)) (u (θ j))) atTop (𝓝 0) := hr.comp hθ.tendsto_atTop
  have hA : Tendsto (fun j => secondOrderOperator hab (Q (p (θ j))) (u (θ j))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) _ hrθ
    intro j
    exact (le_add_of_nonneg_right infDist_nonneg).trans (le_add_of_nonneg_right infDist_nonneg)
  have hQc := (hQ.tendsto p₀).comp hpθ
  have hAv : secondOrderOperator hab (Q p₀) v = 0 :=
    secondOrderOperator_eq_zero_of_limits hab hQc hw h0 hA
  have hLd : Tendsto (fun j => infDist (euclideanTrace hab ⟨a, le_rfl, hab.le⟩ (u (θ j)))
      (range (L (p (θ j))))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => infDist_nonneg) _ hrθ
    intro j
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right infDist_nonneg)
  have hRd : Tendsto (fun j => infDist (euclideanTrace hab ⟨b, hab.le, le_rfl⟩ (u (θ j)))
      (range (R (p (θ j))))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => infDist_nonneg) _ hrθ
    exact fun j => le_add_of_nonneg_left (add_nonneg (norm_nonneg _) infDist_nonneg)
  have hLv := ContinuousSubspaces.mem_range_of_tendsto_infDist L hL hinjL hpθ
    (tendsto_euclideanTrace_of_representatives hab ⟨a, le_rfl, hab.le⟩ h0 h1) hLd
  have hRv := ContinuousSubspaces.mem_range_of_tendsto_infDist R hR hinjR hpθ
    (tendsto_euclideanTrace_of_representatives hab ⟨b, hab.le, le_rfl⟩ h0 h1) hRd
  have hvzero := hkernel p₀ v hAv hLv hRv
  rw [hvzero] at h0 h1
  have hstrong := tendsto_zero_of_residual_and_first_order hab hQc h0 h1 hA
  have hnorm := hstrong.norm
  have he : (fun j => ‖u (θ j)‖) = fun _ => (1 : ℝ) := funext fun j => (hu (θ j)).1
  change Tendsto (fun j => ‖u (θ j)‖) atTop (𝓝 ‖(0 : IntervalH2 E a b)‖) at hnorm
  rw [he, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end GiantVortex.IntervalH2Analysis
end
