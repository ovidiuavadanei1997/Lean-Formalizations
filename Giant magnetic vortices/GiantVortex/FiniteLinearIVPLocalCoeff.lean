module

public import GiantVortex.FiniteLinearIVPContinuation
public import Mathlib.Topology.Order.ProjIcc

/-! Ordinary finite-interval refinement. Original
coefficients need continuity only on the actual finite time interval. -/

public section

open Set

namespace GiantVortex.LinearIVP

local notation "E" => (Fin 4 → ℝ)

/-- A coefficient function continuous only on the given finite closed
interval produces an actual path there, with unrestricted same-data
interval uniqueness. Off-interval values and regularity are irrelevant. -/
theorem exists_finite_linear_ivp_of_continuousOn
    (A : ℝ → (E →L[ℝ] E)) (a b t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) (z₀ : E) :
    ∃ f : ℝ → E, f t₀ = z₀ ∧ ContinuousOn f (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t) ∧
      ∀ g : ℝ → E, g t₀ = z₀ → ContinuousOn g (Icc a b) →
        (∀ t ∈ Icc a b, HasDerivWithinAt g (A t (g t)) (Icc a b) t) →
          EqOn f g (Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let clamp : ℝ → ℝ := fun t => max a (min b t)
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hmem (t : ℝ) : clamp t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hfix (t : ℝ) (ht : t ∈ Icc a b) : clamp t = t := by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let Aext : ℝ → (E →L[ℝ] E) := fun t => A (clamp t)
  have hAext : Continuous Aext := hA.comp_continuous hclamp hmem
  obtain ⟨f, hf₀, hf, hdf, huniq⟩ := exists_finite_linear_ivp Aext hAext a b t₀ ht₀ z₀
  refine ⟨f, hf₀, hf, ?_, ?_⟩
  · intro t ht
    simpa only [Aext, hfix t ht] using hdf t ht
  · intro g hg₀ hg hdg
    apply huniq g hg₀ hg
    intro t ht
    simpa only [Aext, hfix t ht] using hdg t ht

end GiantVortex.LinearIVP

end
