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
theorem hasDerivWithinAt_on_closed_right_ray
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (S : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Ici S))
    (hdf : ∀ t : ℝ, S < t → HasDerivAt f (A t (f t)) t) :
    ∀ t ∈ Ici S, HasDerivWithinAt f (A t (f t)) (Ici S) t := by
  have hcv : ContinuousOn (fun t => A t (f t)) (Ici S) := hA.continuousOn.clm_apply hf
  have heq : deriv f =ᶠ[𝓝[>] S] (fun t => A t (f t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hdf t ht).deriv
  have hlimit : Tendsto (deriv f) (𝓝[>] S) (𝓝 (A S (f S))) :=
    Filter.Tendsto.congr' heq.symm ((hcv S self_mem_Ici).mono Ioi_subset_Ici_self)
  have hboundary : HasDerivWithinAt f (A S (f S)) (Ici S) S :=
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi S)
      (fun t ht => (hdf t ht).differentiableAt.differentiableWithinAt)
      ((hf S self_mem_Ici).mono Ioi_subset_Ici_self)
      self_mem_nhdsWithin hlimit
  intro t ht
  rcases eq_or_lt_of_le ht with htime | htime
  · subst t
    exact hboundary
  · exact (hdf t htime).hasDerivWithinAt

/-- The actual closed-ray integral identity needs no total derivative or
supplied within derivative at the cutoff. Integrability is produced from
continuity of the actual field along the given finite state segment. -/
theorem integral_eq_sub_on_closed_right_ray
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (S : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Ici S))
    (hdf : ∀ t : ℝ, S < t → HasDerivAt f (A t (f t)) t)
    (b : ℝ) (hb : S ≤ b) :
    (∫ t in S..b, A t (f t)) = f b - f S := by
  have hsub : Icc S b ⊆ Ici S := fun _ ht => ht.1
  have hcv : ContinuousOn (fun t => A t (f t)) (Icc S b) :=
    (hA.continuousOn.clm_apply hf).mono hsub
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (hf.mono hsub)
    (fun t ht => hdf t ht.1) (ContinuousOn.intervalIntegrable_of_Icc hb hcv)

/-- Every actual continuous closed-right-ray state satisfying the
interior ODE has exactly one whole-line actual extension. No boundary
derivative, compatibility or global coefficient bound is assumed. -/
theorem existsUnique_global_extension_of_right_ray
    (A : ℝ → (E →L[ℝ] E)) (hA : Continuous A) (S : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Ici S))
    (hdf : ∀ t : ℝ, S < t → HasDerivAt f (A t (f t)) t) :
    ∃! g : ℝ → E, (∀ t : ℝ, HasDerivAt g (A t (g t)) t) ∧ EqOn g f (Ici S) := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_global_linear_ivp A hA S (f S)
  have hdfclosed := hasDerivWithinAt_on_closed_right_ray A hA S f hf hdf
  have heq : EqOn g f (Ici S) := by
    intro t ht
    have hsub : Icc S t ⊆ Ici S := fun _ hs => hs.1
    have heqfinite := finite_path_unique A hA S t S ⟨le_rfl, ht⟩ g f
      (fun s _ => (hg.2 s).continuousAt.continuousWithinAt)
      (fun s _ => (hg.2 s).hasDerivWithinAt) (hf.mono hsub)
      (fun s hs => (hdfclosed s (hsub hs)).mono hsub) hg.1
    exact heqfinite ⟨ht, le_rfl⟩
  refine ⟨g, ⟨hg.2, heq⟩, ?_⟩
  intro g' hg'
  exact huniq g' ⟨hg'.2 self_mem_Ici, hg'.1⟩

end GiantVortex.LinearIVP

end
