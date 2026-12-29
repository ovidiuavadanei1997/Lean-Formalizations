module

import GiantVortex.Internal.SaturatingBesselComparisonProviderV1
public import GiantVortex.Frozen.ModifiedBesselIV1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected

public section
open Set MeasureTheory
namespace GiantVortex

/-- Lemma 8.4. The normalized recessive modes and forward Green responses
approach their planar counterparts with a saturating weight on the ray.
The same radius threshold works for both pairs and every admissible gap. -/
theorem saturating_bessel_comparison :
∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J → ∀ K : ℝ, 1 ≤ K →
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ A : ℝ, 0 < A ∧
  (∀ R : ℝ, R₀ ≤ R →
    let ω : ℝ → ℝ := fun y => min ((1 + y - K) / (R + K)) 1
    ω K = 1 / (R + K) ∧
    ∀ β ∈ J, ∀ q : ℝ, ∀ ν : Fin 2,
      ((q = Real.sqrt 2 ∧ ν = 1) ∨ (q = Real.sqrt (2 * (β : ℝ)) ∧ ν = 0)) →
      let b : ℝ → ℝ := fun y => Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) *
        ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)
      let d : ℝ → ℝ := fun y => b y - Real.exp (-q * y)
      (∀ y ≥ K, DifferentiableAt ℝ d y ∧ DifferentiableAt ℝ (deriv d) y) ∧
      ∀ j : ℕ, j ≤ 2 →
        (∀ y ≥ K, Real.exp (q * y) * |iteratedDeriv j d y| ≤ A * ω y) ∧
        |iteratedDeriv j d K| ≤ A / R) ∧
  ∀ δ : ℝ, 0 < 4 * δ →
    4 * δ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))) →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, R₀ ≤ R → ∀ β ∈ J, ∀ q : ℝ, ∀ ν : Fin 2,
      ((q = Real.sqrt 2 ∧ ν = 1) ∨ (q = Real.sqrt (2 * (β : ℝ)) ∧ ν = 0)) →
      ∀ F : ℝ → ℝ, ContinuousOn F (Ici K) → ∀ M : ℝ, 0 < M →
      (∀ s ≥ K, |F s| ≤ M * Real.exp (-(q + 4 * δ) * s)) →
      let f : ℝ → ℝ := fun y => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)
      let g : ℝ → ℝ := fun y => ModifiedBessel.I ν.val (q * (R + y))
      let G : ℝ → ℝ → ℝ := fun y s => (R + s) * (f y * g s - g y * f s)
      let P : ℝ → ℝ → ℝ := fun y s => Real.sinh (q * (s - y)) / q
      let d : ℝ → ℝ := fun y =>
        (∫ s in Ici y, G y s * F s) - ∫ s in Ici y, P y s * F s
      (∀ y ≥ K, IntegrableOn (fun s => G y s * F s) (Ici y) ∧
        IntegrableOn (fun s => P y s * F s) (Ici y)) ∧
      (∀ y ≥ K, DifferentiableWithinAt ℝ d (Ici K) y ∧
        DifferentiableWithinAt ℝ (derivWithin d (Ici K)) (Ici K) y) ∧
      ∀ j : ℕ, j ≤ 2 →
        (∀ y ≥ K, |iteratedDerivWithin j d (Ici K) y| ≤
          B * M * min ((1 + y - K) / (R + K)) 1 * Real.exp (-(q + 2 * δ) * y)) ∧
        |iteratedDerivWithin j d (Ici K) K| ≤ B * M / R :=

by exact GiantVortex.Internal.saturating_bessel_comparison_v1

end GiantVortex
end

