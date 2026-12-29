module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import GiantVortex.RadialH1Primitive
import GiantVortex.CompactTestPrimitive
import GiantVortex.WeakDerivativeConstancy
import GiantVortex.LocalH1Primitive
import GiantVortex.RadialAbsoluteValueVariation
import GiantVortex.RadialRawWeakTestTransfer
import GiantVortex.RadialRepresentativeEndpointLimits
import GiantVortex.LocalH1Representative
import GiantVortex.RadialEnergyRepresentativeCongruence
import GiantVortex.RadialProfileRepresentativeNormalization
import GiantVortex.RadialRawContinuousCompetitorTransfer
import GiantVortex.PositiveDilationWeakDerivative
import GiantVortex.PositiveDilationLocalLp
import GiantVortex.PositiveDilationEndpoints
import GiantVortex.PositiveRayDilation
import GiantVortex.PositiveDilationRadialEnergy
import GiantVortex.ScalarScaleMinimumBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace GiantVortex.Internal

theorem scaling_virial_v1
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
  by_cases hzero : n = 0
  · subst n
    norm_num at hn
  · intro S E q hq hmin
    rcases hq with
      ⟨hlocal, hweak, hnonneg, hφzero, hazero, hφinf, hainf,
        hMagnetic, hGradient, hCoupling, hPotential⟩
    have hbase :
        E q =
          (∫ r in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) +
          (∫ r in Ioi (0 : ℝ), r * (q.1.2 r) ^ 2) +
          (∫ r in Ioi (0 : ℝ),
            (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) +
          (∫ r in Ioi (0 : ℝ),
            (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) := by
      simpa only [E, div_one, one_pow, one_mul] using
        (GiantVortex.RadialScalingOrdinary.radial_energy_dilate_pos
          (n : ℝ) (β : ℝ) 1 q.1.1 q.1.2 q.2.1 q.2.2
          (by norm_num) hMagnetic hGradient hCoupling hPotential)
    apply GiantVortex.RadialScalingOrdinary.scalar_scale_minimum_balance
      (∫ r in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2)
      (∫ r in Ioi (0 : ℝ), (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2)
      ((∫ r in Ioi (0 : ℝ), r * (q.1.2 r) ^ 2) +
        (∫ r in Ioi (0 : ℝ),
          (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2))
    intro t ht
    let p : (((ℝ → ℝ) × (ℝ → ℝ)) × ((ℝ → ℝ) × (ℝ → ℝ))) :=
      ((fun r => q.1.1 (r / t), fun r => q.1.2 (r / t) / t),
        (fun r => q.2.1 (r / t), fun r => q.2.2 (r / t) / t))
    obtain ⟨hint, _⟩ :=
      GiantVortex.RadialScalingOrdinary.radial_four_energy_terms_dilate_pos
        (n : ℝ) (β : ℝ) t q.1.1 q.1.2 q.2.1 q.2.2 ht
        hMagnetic hGradient hCoupling hPotential
    obtain ⟨hφzero', hφinf', hφnonneg'⟩ :=
      GiantVortex.RadialScalingOrdinary.positive_dilation_endpoints_and_nonneg
        q.1.1 t 0 1 ht hφzero hφinf
        (fun r hr => (hnonneg r hr).1)
    obtain ⟨hazero', hainf', hanonneg'⟩ :=
      GiantVortex.RadialScalingOrdinary.positive_dilation_endpoints_and_nonneg
        q.2.1 t 1 0 ht hazero hainf
        (fun r hr => (hnonneg r hr).2)
    have hp : p ∈ S := by
      refine ⟨?_, ?_, ?_, hφzero', hazero', hφinf', hainf', hint⟩
      · intro A B hA hAB
        exact ⟨
          GiantVortex.RadialScalingOrdinary.local_memLp_two_comp_div_pos
            q.1.1 t ht
            (fun a b ha hab => (hlocal a b ha hab).1) A B hA hAB,
          GiantVortex.RadialScalingOrdinary.local_memLp_two_comp_div_div_const_pos
            q.1.2 t ht
            (fun a b ha hab => (hlocal a b ha hab).2.1) A B hA hAB,
          GiantVortex.RadialScalingOrdinary.local_memLp_two_comp_div_pos
            q.2.1 t ht
            (fun a b ha hab => (hlocal a b ha hab).2.2.1) A B hA hAB,
          GiantVortex.RadialScalingOrdinary.local_memLp_two_comp_div_div_const_pos
            q.2.2 t ht
            (fun a b ha hab => (hlocal a b ha hab).2.2.2) A B hA hAB⟩
      · intro ψ hψ hcompact hsupport
        exact ⟨
          GiantVortex.RadialScalingOrdinary.weak_derivative_comp_div_pos
            q.1.1 q.1.2 t ht
            (fun χ hχ hc hs => (hweak χ hχ hc hs).1)
            ψ hψ hcompact hsupport,
          GiantVortex.RadialScalingOrdinary.weak_derivative_comp_div_pos
            q.2.1 q.2.2 t ht
            (fun χ hχ hc hs => (hweak χ hχ hc hs).2)
            ψ hψ hcompact hsupport⟩
      · intro r hr
        exact ⟨hφnonneg' r hr, hanonneg' r hr⟩
    have hscaled :
        E p =
          (∫ r in Ioi (0 : ℝ),
            (n : ℝ) ^ 2 / (2 * r) * (q.2.2 r) ^ 2) / t ^ 2 +
          (∫ r in Ioi (0 : ℝ), r * (q.1.2 r) ^ 2) +
          (∫ r in Ioi (0 : ℝ),
            (n : ℝ) ^ 2 / r * (q.2.1 r) ^ 2 * (q.1.1 r) ^ 2) +
          t ^ 2 * (∫ r in Ioi (0 : ℝ),
            (β : ℝ) / 2 * r * (1 - (q.1.1 r) ^ 2) ^ 2) :=
      GiantVortex.RadialScalingOrdinary.radial_energy_dilate_pos
        (n : ℝ) (β : ℝ) t q.1.1 q.1.2 q.2.1 q.2.2 ht
        hMagnetic hGradient hCoupling hPotential
    have hle := hmin p hp
    rw [hbase, hscaled] at hle
    linarith

end GiantVortex.Internal

end
