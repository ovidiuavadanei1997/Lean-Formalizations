module

public import GiantVortex.ExteriorC2Space
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import GiantVortex.ExteriorBesselPolynomialDifferences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two right-tail nonlinearities from Lemma 8.5 in the weighted forcing spaces.
The extra exponent ρ is the spectral margin used in the Volterra estimate. -/

noncomputable section
public section
open Set BoundedContinuousFunction
namespace GiantVortex.RightTail

private theorem exists_decay_factor (K : Ioi (0 : ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    ∃ f : Ici (K : ℝ) →ᵇ ℝ, ∀ y, f y = Real.exp (-p * (y : ℝ)) :=
  ⟨ofNormedAddCommGroup (fun y => Real.exp (-p * (y : ℝ))) (by fun_prop)
    (Real.exp (-p * (K : ℝ))) (fun y => by
      simpa only [Real.norm_eq_abs, Real.abs_exp] using
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left y.property (neg_nonpos.mpr hp))),
    fun _ => rfl⟩

/-- Factor out the slowest decays, leaving bounded coefficients on normalized fields. -/
private theorem source_identity (β m μ ρ y x h : ℝ) :
    let G := Real.exp (-m * y) * x
    let H := Real.exp (-μ * y) * h
    let a := Real.exp (-(μ - ρ) * y)
    let d := Real.exp (-(2 * m - μ - ρ) * y)
    a * x * h * (-4 + 2 * H) =
      Real.exp ((m + ρ) * y) * (-4 * G * H + 2 * G * H ^ 2) ∧
    -(d * x ^ 2 * (1 - H) + β * (a * h ^ 2 * (3 - H))) =
      Real.exp ((μ + ρ) * y) * (-(G ^ 2 - G ^ 2 * H + 3 * β * H ^ 2 - β * H ^ 3)) := by
  constructor <;> simp only [neg_mul, add_mul, sub_mul, two_mul, Real.exp_neg, Real.exp_add,
    Real.exp_sub] <;> field_simp; ring

/-- The exponentially weighted polynomial sources are smooth in the paired exterior norm.
On every radius-`b` closed ball the same explicit decay factor bounds both differences. -/
theorem exists_sources (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) {ρ : ℝ}
    (hρ : 0 < ρ) (hg : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ)))) :
    ∃ S : ExteriorC2Space β K → ((Ici (K : ℝ) →ᵇ ℝ) × (Ici (K : ℝ) →ᵇ ℝ)),
      ContDiff ℝ 2 S ∧ S 0 = 0 ∧
      (∀ u (y : Ici (K : ℝ)),
        let G := PairedHalfLineC2.fieldG u 0 y
        let H := PairedHalfLineC2.fieldH u 0 y
        (S u).1 y = Real.exp ((Real.sqrt 2 + ρ) * (y : ℝ)) * (-4 * G * H + 2 * G * H ^ 2) ∧
        (S u).2 y = Real.exp ((Real.sqrt (2 * (β : ℝ)) + ρ) * (y : ℝ)) *
          (-(G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3))) ∧
      ∀ b : ℝ, 0 ≤ b → ∀ u v, ‖u‖ ≤ b → ‖v‖ ≤ b →
        ‖S u - S v‖ ≤ (34 * b + 21 * b ^ 2) * ‖u - v‖ * Real.exp (-(3 * ρ) * (K : ℝ)) := by
  let m := Real.sqrt 2
  let μ := Real.sqrt (2 * (β : ℝ))
  obtain ⟨hc, hA, _, hD, _⟩ := ExteriorPolynomial.spectral_margin hρ hg
  obtain ⟨A, hA'⟩ := exists_decay_factor K (hc.le.trans hA)
  obtain ⟨D, hD'⟩ := exists_decay_factor K (hc.le.trans hD)
  obtain ⟨W, hW⟩ := exists_decay_factor K (Real.sqrt_nonneg (2 * (β : ℝ)))
  let inclusion := (PairedHalfLineC2.jetSubmodule K (PairedHalfLineC2.expWeight K m)
    (PairedHalfLineC2.expWeight K μ)).subtypeL
  let X := (PairedHalfLineC2.projectG K 0).comp inclusion
  let Y := (PairedHalfLineC2.projectH K 0).comp inclusion
  let C := BoundedContinuousFunction.const (Ici (K : ℝ)) (β := ℝ)
  let S := fun u : ExteriorC2Space β K =>
    (A * X u * Y u * (C (-4) + C 2 * (W * Y u)),
      -(D * X u ^ 2 * (C 1 - W * Y u) + C β * (A * Y u ^ 2 * (C 3 - W * Y u))))
  have hs : ∀ (u : ExteriorC2Space β K) (y : Ici (K : ℝ)),
      let G := PairedHalfLineC2.fieldG u 0 y
      let H := PairedHalfLineC2.fieldH u 0 y
      (S u).1 y = Real.exp ((m + ρ) * (y : ℝ)) * (-4 * G * H + 2 * G * H ^ 2) ∧
      (S u).2 y = Real.exp ((μ + ρ) * (y : ℝ)) *
        (-(G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3)) := fun u y => by
    simp only [S, C, mul_apply, BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.sub_apply, pow_apply, BoundedContinuousFunction.neg_apply,
      const_apply, hA', hD', hW]
    exact source_identity β m μ ρ y (X u y) (Y u y)
  refine ⟨S, ?_, ?_, hs, ?_⟩
  · unfold S
    fun_prop
  · simp only [S, map_zero, mul_zero, zero_mul, sq, add_zero, neg_zero]
    rfl
  intro b hb u v hu hv
  have hd := ExteriorPolynomial.source_difference_bounds β K u v
    (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr hv) hρ hg
  rw [Prod.norm_def]
  refine max_le ?_ ?_ <;> refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => ?_
  · rw [Prod.fst_sub, BoundedContinuousFunction.sub_apply, (hs u y).1, (hs v y).1,
      ← mul_sub, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine (hd y).1.trans ?_
    gcongr <;> norm_num
  · rw [Prod.snd_sub, BoundedContinuousFunction.sub_apply, (hs u y).2, (hs v y).2,
      ← mul_sub, Real.norm_eq_abs, abs_mul, Real.abs_exp, neg_sub_neg, abs_sub_comm]
    refine (hd y).2.trans ?_
    gcongr <;> norm_num

end GiantVortex.RightTail
end
