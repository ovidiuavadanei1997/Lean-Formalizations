module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite-interval continuation through zeros for two supplied scalar
solutions of the same equation. A coefficient bound is produced from its
actual compact-interval continuity. Unelaborated ordinary proof source. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateScalarFiniteContinuation

theorem scale_unique_on_Icc {a b A : ℝ}
    (p u up v vp : ℝ → ℝ) (hp : ContinuousOn p (Icc a b))
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (up x) (Icc a b) x)
    (hup : ∀ x ∈ Icc a b, HasDerivWithinAt up (p x * u x) (Icc a b) x)
    (hv : ∀ x ∈ Icc a b, HasDerivWithinAt v (vp x) (Icc a b) x)
    (hvp : ∀ x ∈ Icc a b, HasDerivWithinAt vp (p x * v x) (Icc a b) x)
    (hu₀ : u a = A * v a) (hup₀ : up a = A * vp a) :
    ∀ x ∈ Icc a b, u x = A * v x ∧ up x = A * vp x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  let K : ℝ := max 1 C
  have hKone : 1 ≤ K := le_max_left 1 C
  have hKnonneg : 0 ≤ K := le_trans (by norm_num) hKone
  let f : ℝ → ℝ × ℝ := fun t => (u t - A * v t, up t - A * vp t)
  let df : ℝ → ℝ × ℝ := fun t =>
    (up t - A * vp t, p t * (u t - A * v t))
  have huc : ContinuousOn u (Icc a b) := HasDerivWithinAt.continuousOn hu
  have hupc : ContinuousOn up (Icc a b) := HasDerivWithinAt.continuousOn hup
  have hvc : ContinuousOn v (Icc a b) := HasDerivWithinAt.continuousOn hv
  have hvpc : ContinuousOn vp (Icc a b) := HasDerivWithinAt.continuousOn hvp
  have hfc : ContinuousOn f (Icc a b) :=
    (huc.fun_sub (hvc.const_mul A)).prodMk (hupc.fun_sub (hvpc.const_mul A))
  have hdf : ∀ t ∈ Ico a b, HasDerivWithinAt f (df t) (Ici t) t := by
    intro t ht
    have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hfirst := (hu t htcc).fun_sub ((hv t htcc).const_mul A)
    have hsecond : HasDerivWithinAt (fun s => up s - A * vp s)
        (p t * (u t - A * v t)) (Icc a b) t := by
      convert (hup t htcc).fun_sub ((hvp t htcc).const_mul A) using 1
      ring
    exact (hfirst.prodMk hsecond).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
  have hfzero : f a = 0 := by
    change (u a - A * v a, up a - A * vp a) = (0, 0)
    rw [hu₀, hup₀, sub_self, sub_self]
  have hbound : ∀ t ∈ Ico a b, ‖df t‖ ≤ K * ‖f t‖ := by
    intro t ht
    have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hpK : ‖p t‖ ≤ K := (hC t htcc).trans (le_max_right 1 C)
    change ‖(up t - A * vp t, p t * (u t - A * v t))‖ ≤ K * ‖f t‖
    rw [Prod.norm_mk]
    apply max_le
    · calc
        ‖up t - A * vp t‖ ≤ ‖f t‖ := norm_snd_le (f t)
        _ ≤ K * ‖f t‖ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hKone (norm_nonneg (f t))
    · rw [norm_mul]
      exact mul_le_mul hpK (norm_fst_le (f t))
        (norm_nonneg (u t - A * v t)) hKnonneg
  intro x hx
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := K) hfc hdf hfzero hbound x hx
  have hfirst : u x - A * v x = 0 := congrArg Prod.fst hz
  have hsecond : up x - A * vp x = 0 := congrArg Prod.snd hz
  exact ⟨sub_eq_zero.mp hfirst, sub_eq_zero.mp hsecond⟩

end GiantVortex.PrivateScalarFiniteContinuation

end
