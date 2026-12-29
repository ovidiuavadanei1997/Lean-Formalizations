module

public import GiantVortex.GlobalLinearIVP
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Ordinary closed-ray linear-IVP infrastructure.
The state is only continuous at the cutoff; its boundary within derivative
is derived from its actual interior equation and continuity. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LinearIVP

local notation "E" => (Fin 4 → ℝ)

/-- An actual continuous closed-ray state with the ODE on its open
interior satisfies the actual one-sided ODE at its cutoff as well. -/
theorem hasDerivWithinAt_on_closed_left_ray
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (S : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Iic S))
    (hdf : ∀ t : ℝ, t < S → HasDerivAt f (A t (f t)) t) :
    ∀ t ∈ Iic S, HasDerivWithinAt f (A t (f t)) (Iic S) t := by
  have hcv : ContinuousOn (fun t => A t (f t)) (Iic S) := hA.continuousOn.clm_apply hf
  have heq : deriv f =ᶠ[𝓝[<] S] (fun t => A t (f t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hdf t ht).deriv
  have hlimit : Tendsto (deriv f) (𝓝[<] S) (𝓝 (A S (f S))) :=
    Filter.Tendsto.congr' heq.symm ((hcv S self_mem_Iic).mono Iio_subset_Iic_self)
  have hboundary : HasDerivWithinAt f (A S (f S)) (Iic S) S :=
    hasDerivWithinAt_Iic_of_tendsto_deriv (s := Iio S)
      (fun t ht => (hdf t ht).differentiableAt.differentiableWithinAt)
      ((hf S self_mem_Iic).mono Iio_subset_Iic_self)
      self_mem_nhdsWithin hlimit
  intro t ht
  rcases lt_or_eq_of_le ht with htime | htime
  · exact (hdf t htime).hasDerivWithinAt
  · subst t
    exact hboundary

/-- Every actual continuous closed-left-ray state satisfying the
interior ODE has exactly one whole-line actual extension. No boundary
derivative, compatibility or global coefficient bound is assumed. -/
theorem existsUnique_global_extension_of_left_ray
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (S : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Iic S))
    (hdf : ∀ t : ℝ, t < S → HasDerivAt f (A t (f t)) t) :
    ∃! g : ℝ → E, (∀ t : ℝ, HasDerivAt g (A t (g t)) t) ∧ EqOn g f (Iic S) := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_global_linear_ivp A hA S (f S)
  have hdfclosed := hasDerivWithinAt_on_closed_left_ray A hA S f hf hdf
  have heq : EqOn g f (Iic S) := by
    intro t ht
    have hsub : Icc t S ⊆ Iic S := fun _ hs => hs.2
    have heqfinite := finite_path_unique A hA t S S ⟨ht, le_rfl⟩ g f
      (fun s _ => (hg.2 s).continuousAt.continuousWithinAt)
      (fun s _ => (hg.2 s).hasDerivWithinAt) (hf.mono hsub)
      (fun s hs => (hdfclosed s (hsub hs)).mono hsub) hg.1
    exact heqfinite ⟨le_rfl, ht⟩
  refine ⟨g, ⟨hg.2, heq⟩, ?_⟩
  intro g' hg'
  exact huniq g' ⟨hg'.2 self_mem_Iic, hg'.1⟩

end GiantVortex.LinearIVP

end
