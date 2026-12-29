module

public import GiantVortex.IntervalH2Compactness
public import GiantVortex.IntervalPotentialOperator

/-! A weak homogeneous second-order equation gives classical derivatives on the closed interval. -/

noncomputable section
public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- Each weak derivative integrates to the increment of the canonical representative. -/
theorem integral_component (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b)
    (x y : Icc a b) :
    (∫ t in (x : ℝ)..y, component i.succ u t) =
      representative hab i u y - representative hab i u x := by
  obtain ⟨f, hf, heq, hd, _⟩ := exists_ac_memLp_representative hab
    (Lp.memLp (component i.castSucc u)) (Lp.memLp (component i.succ u)) (weak_identity u i)
  rw [representative_eq_of_ac hab i u hf heq x, representative_eq_of_ac hab i u hf heq y]
  exact integral_eq_sub_on_subinterval hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
      ((Lp.memLp (component i.succ u)).integrable (by norm_num))) hd x.property y.property

/-- A homogeneous weak solution has the expected classical second derivative, including endpoints. -/
theorem hasDerivWithinAt_first_of_equation (hab : a < b) (Q : C(Icc a b, F →L[ℝ] F))
    (u : IntervalH2 F a b) (hAu : secondOrderOperator hab Q u = 0) (x : Icc a b) :
    HasDerivWithinAt (extend hab (representative hab 1 u))
      (Q x (representative hab 0 u x)) (Icc a b) x := by
  let g : C(Icc a b, F) := ⟨fun x => Q x (representative hab 0 u x),
    Q.continuous.clm_apply (representative hab 0 u).continuous⟩
  have h2 : component 2 u = potentialMultiply hab Q (component 0 u) :=
    sub_eq_zero.mp hAu
  have he : (fun t => component 2 u t) =ᵐ[volume.restrict (Icc a b)] extend hab g := by
    rw [h2]
    filter_upwards [coeFn_potentialMultiply hab Q (component 0 u),
      represents_representative hab 0 u, ae_restrict_mem measurableSet_Icc] with t ht hr hm
    rw [ht, show component 0 u t = representative hab 0 u ⟨t, hm⟩ from hr hm,
      show extend hab Q t = Q ⟨t, hm⟩ from extend_apply hab Q ⟨t, hm⟩,
      show extend hab g t = g ⟨t, hm⟩ from extend_apply hab g ⟨t, hm⟩]
    rfl
  apply hasDerivWithinAt_of_integral_eq hab (representative hab 1 u) g _ x
  intro s t
  rw [← integral_component hab 1 u s t]
  exact intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)) he.symm)

end GiantVortex.IntervalH2Analysis
end
