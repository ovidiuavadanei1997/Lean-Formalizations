module

import GiantVortex.Internal.ScalingVirialProviderV1
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace GiantVortex

/-- Magnetic and potential energies agree for a minimum over the full displayed raw class. -/
theorem scaling_virial
    (n : ℕ) (hn : 1 ≤ n) (β : Ioo (0 : ℝ) 4) :
  let S : Set (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) :=
    {q |
      (∀ A B : ℝ, 0 < A → A ≤ B →
        MemLp q.1.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.1.2 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.1 2 (volume.restrict (Icc A B)) ∧
        MemLp q.2.2 2 (volume.restrict (Icc A B))) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
        (∫ r : ℝ, q.1.1 r * deriv ψ r) = -(∫ r : ℝ, q.1.2 r * ψ r) ∧
        (∫ r : ℝ, q.2.1 r * deriv ψ r) = -(∫ r : ℝ, q.2.2 r * ψ r)) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ q.1.1 r ∧ 0 ≤ q.2.1 r) ∧
      Tendsto q.1.1 (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto q.2.1 (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto q.1.1 atTop (𝓝 1) ∧ Tendsto q.2.1 atTop (𝓝 0) ∧
      IntegrableOn (fun r : ℝ => (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r * (q.1.2 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) (Ioi 0) ∧
      IntegrableOn
        (fun r : ℝ => (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) (Ioi 0)}
  let E : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) → ℝ :=
    fun q => ∫ r in Ioi (0 : ℝ),
      (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2 + r * (q.1.2 r) ^ 2 +
      (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2 +
      (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2
  ∀ q : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))),
    q ∈ S → (∀ p ∈ S, E q ≤ E p) →
      (∫ r in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) =
        ∫ r in Ioi (0 : ℝ), (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2 :=

by
  exact GiantVortex.Internal.scaling_virial_v1 n hn β

end GiantVortex

end

