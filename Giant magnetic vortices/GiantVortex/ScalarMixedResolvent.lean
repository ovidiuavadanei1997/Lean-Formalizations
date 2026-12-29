module

public import GiantVortex.ContinuousIntervalMixedInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The scalar resolvent identity follows from the common mixed boundary problem. -/

noncomputable section
public section
open Set
namespace GiantVortex.ScalarMixedResolvent
open IntervalC1 ContinuousIntervalMixedInverse

/-- The plus-sign resolvent identity, with second jets proved by subtracting the two equations. -/
theorem operator_difference {K T : ℝ} (hKT : K < T) {V W d dp : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hne : ∀ x ∈ Icc K T, d x ≠ 0)
    (S A : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ),
      (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (S F) x) ∧
        ∀ x : Icc K T, HasDerivWithinAt g (V x * value (S F) x + F x) (Icc K T) (x : ℝ)) ∧
      value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
      value (S F) ⟨T, hKT.le, le_rfl⟩ * dp T - velocity (S F) ⟨T, hKT.le, le_rfl⟩ * d T = 0)
    (hA : ∀ F : C(Icc K T, ℝ),
      (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (A F) x) ∧
        ∀ x : Icc K T, HasDerivWithinAt g (W x * value (A F) x + F x) (Icc K T) (x : ℝ)) ∧
      value (A F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
      value (A F) ⟨T, hKT.le, le_rfl⟩ * dp T - velocity (A F) ⟨T, hKT.le, le_rfl⟩ * d T = 0)
    (Q : C(Icc K T, ℝ)) (hQ : ∀ x : Icc K T, Q x = V x - W x)
    (F : C(Icc K T, ℝ)) :
    S F - A F = S (Q * value (A F)) := by
  let G := Q * value (A F)
  obtain ⟨gs, hgs, hgsd⟩ := (hS F).1
  obtain ⟨ga, hga, hgad⟩ := (hA F).1
  have hdiff : ∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (S F - A F) x) ∧ ∀ x : Icc K T, HasDerivWithinAt g (V x * value (S F - A F) x + G x) (Icc K T) (x : ℝ) := by
    refine ⟨fun t => gs t - ga t, fun x => ?_, fun x => ?_⟩
    · change gs x - ga x = velocity (S F) x - velocity (A F) x
      rw [hgs x, hga x]
    · apply ((hgsd x).sub (hgad x)).congr_deriv
      change V x * value (S F) x + F x - (W x * value (A F) x + F x) = V x * (value (S F) x - value (A F) x) + Q x * value (A F) x
      rw [hQ x]
      ring
  have hleft : value (S F - A F) ⟨K, le_rfl, hKT.le⟩ = 0 := by
    change value (S F) ⟨K, le_rfl, hKT.le⟩ - value (A F) ⟨K, le_rfl, hKT.le⟩ = 0
    rw [(hS F).2.1, (hA F).2.1, sub_self]
  have hright : value (S F - A F) ⟨T, hKT.le, le_rfl⟩ * dp T - velocity (S F - A F) ⟨T, hKT.le, le_rfl⟩ * d T = 0 := by
    change (value (S F) ⟨T, hKT.le, le_rfl⟩ - value (A F) ⟨T, hKT.le, le_rfl⟩) * dp T - (velocity (S F) ⟨T, hKT.le, le_rfl⟩ - velocity (A F) ⟨T, hKT.le, le_rfl⟩) * d T = 0
    linear_combination (hS F).2.2 - (hA F).2.2
  exact intrinsic_mixed_unique_of_within_second hKT hdc hdpc
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx => (hdp x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hne G (S F - A F) (S G) hdiff (hS G).1
    (hleft.trans (hS G).2.1.symm) (hright.trans (hS G).2.2.symm)

/-- Equal nonzero terminal logarithmic slopes define exactly the same Robin condition. -/
theorem right_boundary_iff {d dp r rp v vp : ℝ} (hd : d ≠ 0) (hr : r ≠ 0)
    (hslope : -rp / r = -dp / d) :
    v * rp - vp * r = 0 ↔ v * dp - vp * d = 0 := by
  have hdet : rp * d = dp * r := by
    have h := hslope
    field_simp [hd, hr] at h
    linear_combination -h
  have hW : (v * rp - vp * r) * d = (v * dp - vp * d) * r := by linear_combination v * hdet
  constructor
  · intro h
    rw [h, zero_mul] at hW
    exact (mul_eq_zero.mp hW.symm).resolve_right hr
  · intro h
    rw [h, zero_mul] at hW
    exact (mul_eq_zero.mp hW).resolve_right hd

end GiantVortex.ScalarMixedResolvent
end
