module

public import GiantVortex.CHMOGermParameters
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Uniform classical left-germ families before an arbitrary supplied time

The cutoff is chosen from the actual contraction constants tending to zero.
At that common cutoff the family consists of genuine reconstructed fixed
points and satisfies the proved four-coordinate Cauchy-data estimate. This
module asserts no exit-set property, strip persistence, or global solution.
-/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CHMO

/-- Both actual contraction constants are small at a cutoff strictly before
any supplied time, while the cutoff is also strictly negative. -/
theorem exists_contraction_cutoff_before (κ M : ℝ) (α : Ioo (0 : ℝ) 2) (B : ℝ) :
    ∃ X < min B 0, scalarContractionBound κ M X α < 1 / 2 ∧
      gaugeContractionBound M X α < 1 / 2 := by
  have hφ : ∀ᶠ X : ℝ in atBot, scalarContractionBound κ M X α < 1 / 2 :=
    (scalarContractionBound_tendsto_zero κ M α).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hA : ∀ᶠ X : ℝ in atBot, gaugeContractionBound M X α < 1 / 2 :=
    (gaugeContractionBound_tendsto_zero M α).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨X, hX, hφX, hAX⟩ :=
    ((eventually_lt_atBot (min B 0)).and (hφ.and hA)).exists
  exact ⟨X, hX, hφX, hAX⟩

/-- At any cutoff with the already calculated contraction bounds, actual
fixed points produce a whole bounded-coefficient family of classical germs
with the actual common Cauchy-data parameter estimate. -/
theorem lipschitz_leftGerm_family_at_cutoff (κ M X : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (hM : 0 < M)
    (hφ : scalarContractionBound κ M X α ≤ 1 / 2)
    (hA : gaugeContractionBound M X α ≤ 1 / 2) :
    ∃ Ψ A : {p : ℝ × ℝ // max |p.1| |p.2| ≤ M / 2} → ℝ → ℝ,
      (∀ p, IsLeftGerm κ X α p.val.1 p.val.2 (Ψ p) (A p)) ∧
      ∀ p q,
        max (max |Ψ p X - Ψ q X| |deriv (Ψ p) X - deriv (Ψ q) X|)
          (max |A p X - A q X| |deriv (A p) X - deriv (A q) X|) ≤
        cauchyDataLipschitzBound κ M X α *
          max |p.val.1 - q.val.1| |p.val.2 - q.val.2| := by
  classical
  let P := {p : ℝ × ℝ // max |p.1| |p.2| ≤ M / 2}
  have hex : ∀ p : P, ∃ z : (Iic X →ᵇ ℝ) × (Iic X →ᵇ ℝ),
      ‖z‖ ≤ M ∧ z = (BoundedContinuousFunction.const (Iic X) p.val.1,
        BoundedContinuousFunction.const (Iic X) p.val.2) + nonlinearCorrection κ X α z := by
    intro p
    exact (exists_unique_normalized_fixedPoint α hM hφ hA p.val.1 p.val.2 p.property).exists
  choose Z hZ using hex
  refine ⟨(fun p => psiReconstruction κ α (Z p) p.val.1),
    (fun p => gaugeReconstruction α (Z p) p.val.2), ?_, ?_⟩
  · intro p
    exact reconstruction_isLeftGerm α hα (hZ p).2
  · intro p q
    exact reconstructed_cauchyData_parameter_difference_le α hφ hA
      (hZ p).1 (hZ q).1 (hZ p).2 (hZ q).2

/-- The same actual family can be constructed at one common cutoff before
any prescribed `B`. No contraction or parameter-continuity premise remains
at this outer surface. -/
theorem exists_cutoff_before_lipschitz_leftGerms (κ M : ℝ) (α : Ioo (0 : ℝ) 2)
    (hα : (α : ℝ) ^ 2 = 2 * κ ^ 2) (hM : 0 < M) (B : ℝ) :
    ∃ X < min B 0,
      ∃ Ψ A : {p : ℝ × ℝ // max |p.1| |p.2| ≤ M / 2} → ℝ → ℝ,
        (∀ p, IsLeftGerm κ X α p.val.1 p.val.2 (Ψ p) (A p)) ∧
        ∀ p q,
          max (max |Ψ p X - Ψ q X| |deriv (Ψ p) X - deriv (Ψ q) X|)
            (max |A p X - A q X| |deriv (A p) X - deriv (A q) X|) ≤
          cauchyDataLipschitzBound κ M X α *
            max |p.val.1 - q.val.1| |p.val.2 - q.val.2| := by
  obtain ⟨X, hX, hφ, hA⟩ := exists_contraction_cutoff_before κ M α B
  exact ⟨X, hX, lipschitz_leftGerm_family_at_cutoff κ M X α hα hM hφ.le hA.le⟩

/-- The arbitrary-earlier-cutoff family in the original source range, with
the literal source rate `√2 κ`. -/
theorem exists_cutoff_before_lipschitz_leftGerms_sourceRange (κ M : ℝ)
    (hκ : 0 < κ) (hκ₂ : κ < Real.sqrt 2) (hM : 0 < M) (B : ℝ) :
    ∃ X < min B 0,
      ∃ Ψ A : {p : ℝ × ℝ // max |p.1| |p.2| ≤ M / 2} → ℝ → ℝ,
        (∀ p, IsLeftGerm κ X (leftGermRate κ hκ hκ₂) p.val.1 p.val.2 (Ψ p) (A p)) ∧
        ∀ p q,
          max (max |Ψ p X - Ψ q X| |deriv (Ψ p) X - deriv (Ψ q) X|)
            (max |A p X - A q X| |deriv (A p) X - deriv (A q) X|) ≤
          cauchyDataLipschitzBound κ M X (leftGermRate κ hκ hκ₂) *
            max |p.val.1 - q.val.1| |p.val.2 - q.val.2| :=
  exists_cutoff_before_lipschitz_leftGerms κ M (leftGermRate κ hκ hκ₂)
    (leftGermRate_sq κ hκ hκ₂) hM B

end GiantVortex.CHMO

end
