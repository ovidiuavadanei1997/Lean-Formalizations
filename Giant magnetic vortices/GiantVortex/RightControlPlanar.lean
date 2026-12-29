module

public import GiantVortex.RightControlScaled
public import GiantVortex.RightControlInverse
public import GiantVortex.RightControlEuclidean
import GiantVortex.RightControlLinear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The three scaled estimates in Lemma 8.5, with the same choice of
cutoff for the entire parameter disk and compact coupling set. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

@[expose] def planarBounds (T : ℝ × ℝ → ExteriorC2Space β K)
    (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : Prop :=
  M.toContinuousLinearMap = scaledDerivative T 0 ∧
  ‖M.symm.toContinuousLinearMap‖ ≤ 8/7 ∧
  (∀ h, length2 (M.symm h) ≤ (8/7) * length2 h) ∧
  ∀ z ∈ disk,
    ‖scaledDerivative T z - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1/16 ∧
    ‖scaledDerivative T z - M.toContinuousLinearMap‖ ≤ 1/8 ∧
    (∀ h, length2 (scaledDerivative T z h - h) ≤ (1/8)*length2 h) ∧
    ∀ h, length2 (scaledDerivative T z h - M h) ≤ (1/4)*length2 h

theorem planar_bounds_of_scaled {T : ℝ × ℝ → ExteriorC2Space β K}
    (ht : ∀ z ∈ disk, ‖scaledDerivative T z - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1/16) :
    ∃ M, planarBounds T M := by
  obtain ⟨M,hM,hi,ho⟩ := uniform_inverse_frame ht
  have hm := ht 0 zero_mem_disk
  rw [← hM] at hm
  refine ⟨M,hM,hi,euclidean_inverse M hm,?_⟩
  intro z hz
  refine ⟨ht z hz,ho z hz,?_,?_⟩
  · intro h
    have e := euclidean_operator (by norm_num) (ht z hz) h
    rw [show (2:ℝ)*(1/16) = 1/8 by norm_num] at e
    exact e
  · intro h
    have e := euclidean_operator (by norm_num) (ho z hz) h
    rw [show (2:ℝ)*(1/8) = 1/4 by norm_num] at e
    exact e

theorem uniform_scaled_derivative (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J)
    (b : ℝ) (hb : 0 < b) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : Ioi (0:ℝ), K₀ ≤ (K:ℝ) →
      ∀ β ∈ J, ∀ (a : ℝ × ℝ) (T : ℝ × ℝ → ExteriorC2Space β K),
        chartOn β K none a b T → ∃ M, planarBounds T M := by
  obtain ⟨hρ,hg⟩ := margin_spec J hJ
  obtain ⟨A,hA,K₀,hK₀,hall⟩ := uniform_linear_error _ _ hρ hb
  refine ⟨K₀,hK₀,?_⟩
  intro K hK β hβ a T ht
  obtain ⟨hd,hlin⟩ := hall K hK
  obtain ⟨L,hl,he⟩ := hlin β (hg β hβ) a T ht
  apply planar_bounds_of_scaled
  intro z hz
  exact (scaled_error_bound ht.1 hz hl (mul_nonneg hA.le (Real.exp_pos _).le) (he z hz)).trans hd

end GiantVortex.RightTail
end
