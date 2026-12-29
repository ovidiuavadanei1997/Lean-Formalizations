module

public import GiantVortex.PairedHalfLineC2Exponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FinCases

/-! The physical fields of a paired weighted C² jet are its genuine iterated
within derivatives on the closed ray, including the cutoff. -/

noncomputable section
public section
open Set
namespace GiantVortex.PairedHalfLineC2

/-- Every first-component jet coordinate is the actual iterated within derivative. -/
theorem iteratedDerivWithin_fieldG {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) (x : Ici a) :
    iteratedDerivWithin (j : ℕ) (HalfLineC1.extend (fieldG z 0)) (Ici a) (x : ℝ) =
      fieldG z j x := by
  fin_cases j
  · exact (congrFun iteratedDerivWithin_zero (x : ℝ)).trans
      (HalfLineC1.extend_coe (fieldG z 0) x)
  · exact (congrFun iteratedDerivWithin_one (x : ℝ)).trans
      ((hasDerivWithinAt_fieldG z 0 x).derivWithin (uniqueDiffOn_Ici a x x.property))
  · change iteratedDerivWithin (1 + 1) _ _ _ = _
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact ((hasDerivWithinAt_fieldG z 1 x).congr_of_mem
      (fun t ht => ((hasDerivWithinAt_fieldG z 0 ⟨t, ht⟩).derivWithin
        (uniqueDiffOn_Ici a t ht)).trans
          (HalfLineC1.extend_coe (fieldG z 1) ⟨t, ht⟩).symm)
      x.property).derivWithin (uniqueDiffOn_Ici a x x.property)

/-- Every second-component jet coordinate is the actual iterated within derivative. -/
theorem iteratedDerivWithin_fieldH {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) (x : Ici a) :
    iteratedDerivWithin (j : ℕ) (HalfLineC1.extend (fieldH z 0)) (Ici a) (x : ℝ) =
      fieldH z j x := by
  fin_cases j
  · exact (congrFun iteratedDerivWithin_zero (x : ℝ)).trans
      (HalfLineC1.extend_coe (fieldH z 0) x)
  · exact (congrFun iteratedDerivWithin_one (x : ℝ)).trans
      ((hasDerivWithinAt_fieldH z 0 x).derivWithin (uniqueDiffOn_Ici a x x.property))
  · change iteratedDerivWithin (1 + 1) _ _ _ = _
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact ((hasDerivWithinAt_fieldH z 1 x).congr_of_mem
      (fun t ht => ((hasDerivWithinAt_fieldH z 0 ⟨t, ht⟩).derivWithin
        (uniqueDiffOn_Ici a t ht)).trans
          (HalfLineC1.extend_coe (fieldH z 1) ⟨t, ht⟩).symm)
      x.property).derivWithin (uniqueDiffOn_Ici a x x.property)

/-- The literal sum of paired suprema, expressed in genuine closed-ray derivatives. -/
theorem norm_eq_exponential_iteratedDerivWithin {a p q : ℝ}
    (z : Jet a (expWeight a p) (expWeight a q)) :
    ‖z‖ = ∑ j : Fin 3, ⨆ x : Ici a,
      (Real.exp (p * (x : ℝ)) *
          |iteratedDerivWithin (j : ℕ) (HalfLineC1.extend (fieldG z 0)) (Ici a) (x : ℝ)| +
        Real.exp (q * (x : ℝ)) *
          |iteratedDerivWithin (j : ℕ) (HalfLineC1.extend (fieldH z 0)) (Ici a) (x : ℝ)|) := by
  simp_rw [iteratedDerivWithin_fieldG, iteratedDerivWithin_fieldH]
  exact norm_eq_exponential z

end GiantVortex.PairedHalfLineC2
end
