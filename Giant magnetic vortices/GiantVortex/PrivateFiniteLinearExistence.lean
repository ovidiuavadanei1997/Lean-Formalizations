module

public import GiantVortex.PrivateFiniteLinearContraction
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-! Actual finite-interval existence and uniqueness for a continuous linear
system. No solution, fundamental matrix, primitive or continuation is assumed. -/

public section

open Real Set MeasureTheory

namespace GiantVortex.PrivateFiniteLinearExistence

open PrivateFiniteLinearPicard PrivateFiniteLinearContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_linear_solution_Icc {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (z : E) :
    ∃ u : ℝ → E, u a = z ∧
      ∀ t ∈ Icc a b, HasDerivAt u (A t (u t)) t := by
  let Ac : C(Icc a b, E →L[ℝ] E) :=
    ⟨fun t => A (t : ℝ), hA.comp continuous_subtype_val⟩
  let K : NNReal := ‖Ac‖₊
  let M : ℝ := K + 1
  have hM : 0 < M := by
    dsimp only [M]
    exact add_pos_of_nonneg_of_pos K.property zero_lt_one
  have hKM : (K : ℝ) < M := by dsimp only [M]; linarith
  have hbound : ∀ s ∈ Icc a b, ‖A s‖ ≤ K := by
    intro s hs
    exact Ac.norm_coe_le_norm ⟨s, hs⟩
  obtain ⟨f, hf, _hunique⟩ :=
    exists_unique_dampedPicard_fixedPoint hab M hM A hA K hbound hKM z
  let u : ℝ → E := fun t => z +
    ∫ s : ℝ in a..t, Real.exp (M * (s - a)) • A s (f (Set.projIcc a b hab s))
  refine ⟨u, ?_, ?_⟩
  · simp only [u, intervalIntegral.integral_same, add_zero]
  · intro t ht
    let x : Icc a b := ⟨t, ht⟩
    have hfx : f x = Real.exp (-(M * (t - a))) • u t := by
      exact congrArg (fun g : C(Icc a b, E) => g x) hf
    have hu : Real.exp (M * (t - a)) • f x = u t := by
      rw [hfx, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have hd := primitive_hasDerivAt hab M A hA z f t
    change HasDerivAt u _ t at hd
    apply hd.congr_deriv
    rw [Set.projIcc_of_mem hab ht]
    change Real.exp (M * (t - a)) • A t (f x) = A t (u t)
    rw [← hu, map_smul]

omit [CompleteSpace E] in
theorem linear_solution_unique_Icc {a b : ℝ}
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (u v : ℝ → E)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (A t (v t)) (Icc a b) t)
    (hzero : u a = v a) : EqOn u v (Icc a b) := by
  let Ac : C(Icc a b, E →L[ℝ] E) :=
    ⟨fun t => A (t : ℝ), hA.comp continuous_subtype_val⟩
  let K : NNReal := ‖Ac‖₊
  have hL : ∀ t ∈ Ico a b, LipschitzOnWith K (A t) (univ : Set E) := by
    intro t ht
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := A t) (K := K) (Ac.norm_coe_le_norm ⟨t, ht.1, ht.2.le⟩)).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => (univ : Set E)) hL
    (fun t ht => (hu t ht).continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))
    (fun _ _ => mem_univ _)
    (fun t ht => (hv t ht).continuousWithinAt)
    (fun t ht => (hv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))
    (fun _ _ => mem_univ _) hzero

end GiantVortex.PrivateFiniteLinearExistence

end
