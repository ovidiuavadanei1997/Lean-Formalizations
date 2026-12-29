module

public import GiantVortex.IntervalH2Representatives
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- A clamped extension used only to express calculus on the closed interval. -/
def extend (hab : a < b) (v : C(Icc a b, F)) : ℝ → F := fun x => v (projIcc a b hab.le x)

omit [NormedSpace ℝ F] [CompleteSpace F] in
@[simp] theorem extend_apply (hab : a < b) (v : C(Icc a b, F)) (x : Icc a b) :
    extend hab v x = v x := by simp only [extend, projIcc_of_mem hab.le x.property]

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem continuous_extend (hab : a < b) (v : C(Icc a b, F)) : Continuous (extend hab v) :=
  v.continuous.comp continuous_projIcc

/-- The two canonical continuous representatives are the value and actual derivative on Icc. -/
theorem hasDerivWithinAt_representative (hab : a < b) (u : IntervalH2 F a b) (x : Icc a b) :
    HasDerivWithinAt (extend hab (representative hab 0 u))
      (representative hab 1 u x) (Icc a b) x := by
  obtain ⟨f, g, hf, hg, heqf, heqg, hd, _hda, _hga, _hf2, _hg2⟩ :=
    exists_c1_representative_of_two_weak_derivatives hab
      (Lp.memLp (component 0 u)) (Lp.memLp (component 1 u)) (Lp.memLp (component 2 u))
      (weak_identity u 0) (weak_identity u 1)
  rw [representative_eq_of_ac hab 1 u hg heqg x]
  exact (hd x x.property).congr_of_mem
    (fun y hy => (extend_apply hab _ ⟨y, hy⟩).trans
      (representative_eq_of_ac hab 0 u hf heqf ⟨y, hy⟩)) x.property

/-- Fundamental theorem for the canonical continuous representatives. -/
theorem integral_representative (hab : a < b) (u : IntervalH2 F a b) (x y : Icc a b) :
    (∫ t in (x : ℝ)..y, extend hab (representative hab 1 u) t) =
      representative hab 0 u y - representative hab 0 u x := by
  obtain ⟨f, g, hf, hg, heqf, heqg, _hd, hda, _hga, _hf2, hg2⟩ :=
    exists_c1_representative_of_two_weak_derivatives hab
      (Lp.memLp (component 0 u)) (Lp.memLp (component 1 u)) (Lp.memLp (component 2 u))
      (weak_identity u 0) (weak_identity u 1)
  rw [representative_eq_of_ac hab 0 u hf heqf x, representative_eq_of_ac hab 0 u hf heqf y]
  have hi := integral_eq_sub_on_subinterval hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 (hg2.integrable (by norm_num)))
    hda x.property y.property
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := (uIcc_subset_Icc x.property y.property) ht
  exact (extend_apply hab _ ⟨t, ht'⟩).trans (representative_eq_of_ac hab 1 u hg heqg ⟨t, ht'⟩)

/-- Evaluation of the value or first derivative is bounded and linear. -/
def traceCLM (hab : a < b) (i : Fin 2) (x : Icc a b) : IntervalH2 F a b →L[ℝ] F :=
  (ContinuousMap.evalCLM ℝ x).comp (representativeCLM hab i)

@[simp] theorem traceCLM_apply (hab : a < b) (i : Fin 2) (x : Icc a b) (u : IntervalH2 F a b) :
    traceCLM hab i x u = representative hab i u x := rfl

/-- The joint value/derivative trace at an arbitrary point of the closed interval. -/
def cauchyTrace (hab : a < b) (x : Icc a b) : IntervalH2 F a b →L[ℝ] F × F :=
  (traceCLM hab 0 x).prod (traceCLM hab 1 x)

theorem norm_cauchyTrace_le (hab : a < b) (x : Icc a b) (u : IntervalH2 F a b) :
    ‖cauchyTrace hab x u‖ ≤ traceConstant a b * ‖u‖ := by
  exact max_le (norm_representative_apply_le hab 0 u x) (norm_representative_apply_le hab 1 u x)

/-- Both endpoint trace operators on the full space, with no prescribed values. -/
def endpointTrace (hab : a < b) (right : Bool) : IntervalH2 F a b →L[ℝ] F × F :=
  cauchyTrace hab (if right then ⟨b, hab.le, le_rfl⟩ else ⟨a, le_rfl, hab.le⟩)

/-- The manuscript's four-coordinate order is (ξ, ψ, ξ′, ψ′). -/
def euclideanTrace (hab : a < b) (x : Icc a b) :
    IntervalH2 (EuclideanSpace ℝ (Fin 2)) a b →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).comp (traceCLM hab 0 x),
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).comp (traceCLM hab 0 x),
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).comp (traceCLM hab 1 x),
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).comp (traceCLM hab 1 x)])

@[simp] theorem euclideanTrace_apply (hab : a < b) (x : Icc a b)
    (u : IntervalH2 (EuclideanSpace ℝ (Fin 2)) a b) :
    euclideanTrace hab x u = WithLp.toLp 2 ![
      representative hab 0 u x 0, representative hab 0 u x 1,
      representative hab 1 u x 0, representative hab 1 u x 1] := by
  ext i
  fin_cases i <;> rfl

end GiantVortex.IntervalH2Analysis
end
