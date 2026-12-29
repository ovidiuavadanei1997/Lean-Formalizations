module

public import GiantVortex.PairedHalfLineC2Complete
public import GiantVortex.PairedHalfLineC2Norm
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exponential weights for the genuine paired C² space. The exponent is
unshifted, matching an absolute half-line coordinate. -/

noncomputable section
public section
open Set
namespace GiantVortex.PairedHalfLineC2

/-- The reciprocal of the exponential norm weight on the closed half-line. -/
@[expose] def expWeight (a p : ℝ) : C(Ici a, ℝ) :=
  ⟨fun y => Real.exp (-p * (y : ℝ)), by fun_prop⟩

theorem expWeight_pos (a p : ℝ) (y : Ici a) : 0 < expWeight a p y :=
  Real.exp_pos _

theorem norm_eq_exponential {a p q : ℝ}
    (z : Jet a (expWeight a p) (expWeight a q)) :
    ‖z‖ = ∑ j : Fin 3, ⨆ y : Ici a,
      (Real.exp (p * (y : ℝ)) * |fieldG z j y| +
        Real.exp (q * (y : ℝ)) * |fieldH z j y|) := by
  simpa only [expWeight, ContinuousMap.coe_mk, abs_div, abs_mul, Real.abs_exp,
    neg_mul, mul_neg, Real.exp_neg, div_inv_eq_mul, mul_comm] using
    norm_eq_quotients z (fun y => (expWeight_pos a p y).ne')
      (fun y => (expWeight_pos a q y).ne')

theorem fieldG_abs_le_exp {a p q : ℝ}
    (z : Jet a (expWeight a p) (expWeight a q)) (j : Fin 3) (y : Ici a) :
    |fieldG z j y| ≤ ‖z‖ * Real.exp (-p * (y : ℝ)) := by
  have h := (le_add_of_nonneg_right (abs_nonneg (z.val j y).snd)).trans
    (pointwise_pair_le_norm z j y)
  change |Real.exp (-p * (y : ℝ)) * (z.val j y).fst| ≤ _
  simpa only [abs_mul, Real.abs_exp, mul_comm] using
    mul_le_mul_of_nonneg_left h (Real.exp_pos (-p * (y : ℝ))).le

theorem fieldH_abs_le_exp {a p q : ℝ}
    (z : Jet a (expWeight a p) (expWeight a q)) (j : Fin 3) (y : Ici a) :
    |fieldH z j y| ≤ ‖z‖ * Real.exp (-q * (y : ℝ)) := by
  change |Real.exp (-q * (y : ℝ)) * (z.val j y).snd| ≤ _
  have h := (le_add_of_nonneg_left (abs_nonneg (z.val j y).fst)).trans
    (pointwise_pair_le_norm z j y)
  simpa only [abs_mul, Real.abs_exp, mul_comm] using
    mul_le_mul_of_nonneg_left h (Real.exp_pos (-q * (y : ℝ))).le

end GiantVortex.PairedHalfLineC2
end
