module

public import GiantVortex.IntervalH2Basic
public import GiantVortex.IntervalContinuousRepresentative

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace GiantVortex.IntervalH2Analysis
open IntervalCalculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b : ℝ}

/-- Every function or first derivative class has exactly one continuous representative. -/
theorem existsUnique_representative (hab : a < b) (u : IntervalH2 F a b) (i : Fin 2) :
    ∃! v : C(Icc a b, F), Represents (component i.castSucc u) v :=
  existsUnique_represents_of_weak_derivative hab (Lp.memLp _) (Lp.memLp _)
    (weak_identity u i)

/-- The unique continuous value (`i=0`) or first derivative (`i=1`). -/
def representative (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b) : C(Icc a b, F) :=
  (existsUnique_representative hab u i).exists.choose

/-- Full characterization on the actual interval; uniqueness eliminates all choices. -/
theorem representative_iff (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b)
    (v : C(Icc a b, F)) : v = representative hab i u ↔ Represents (component i.castSucc u) v := by
  constructor
  · rintro rfl
    exact (existsUnique_representative hab u i).exists.choose_spec
  · intro hv
    exact hv.unique hab (existsUnique_representative hab u i).exists.choose_spec

theorem represents_representative (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b) :
    Represents (component i.castSucc u) (representative hab i u) :=
  (representative_iff hab i u _).mp rfl

@[simp] theorem representative_add (hab : a < b) (i : Fin 2) (u v : IntervalH2 F a b) :
    representative hab i (u + v) = representative hab i u + representative hab i v := by
  symm
  apply (representative_iff hab i (u + v) _).mpr
  rw [map_add]
  filter_upwards [Lp.coeFn_add (component i.castSucc u) (component i.castSucc v),
    represents_representative hab i u, represents_representative hab i v] with x hx hu hv
  intro h
  exact hx.trans (congrArg₂ (· + ·) (hu h) (hv h))

@[simp] theorem representative_smul (hab : a < b) (i : Fin 2) (c : ℝ) (u : IntervalH2 F a b) :
    representative hab i (c • u) = c • representative hab i u := by
  symm
  apply (representative_iff hab i (c • u) _).mpr
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (component i.castSucc u),
    represents_representative hab i u] with x hx hu
  intro h
  exact hx.trans (congrArg (c • ·) (hu h))

/-- The canonical continuous map agrees with any absolutely continuous representative. -/
theorem representative_eq_of_ac (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b)
    {f : ℝ → F} (hf : AbsolutelyContinuousOnInterval f a b)
    (heq : component i.castSucc u =ᵐ[volume.restrict (Icc a b)] f)
    (x : Icc a b) : representative hab i u x = f x := by
  let v : C(Icc a b, F) := ⟨fun x => f x, ((uIcc_of_le hab.le) ▸ hf.continuousOn).domRestrict⟩
  have hv : Represents (component i.castSucc u) v := heq.mono fun _ h _ => h
  exact congrArg (fun v : C(Icc a b, F) => v x) ((representative_iff hab i u v).mpr hv).symm

/-- Interval-only trace constant, independent of the Sobolev element. -/
def traceConstant (a b : ℝ) : ℝ := (b - a)⁻¹ * Real.sqrt (b - a) + Real.sqrt (b - a)

theorem traceConstant_nonneg (hab : a < b) : 0 ≤ traceConstant a b := by
  unfold traceConstant
  positivity

/-- Point evaluation of either continuous representative is bounded by the full H² norm. -/
theorem norm_representative_apply_le (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b)
    (x : Icc a b) : ‖representative hab i u x‖ ≤ traceConstant a b * ‖u‖ := by
  obtain ⟨f, hf, heq, hd, hf2⟩ := exists_ac_memLp_representative hab
    (Lp.memLp (component i.castSucc u)) (Lp.memLp (component i.succ u)) (weak_identity u i)
  rw [representative_eq_of_ac hab i u hf heq x]
  have he : (∫ t in Icc a b, ‖f t‖ ^ 2) = ∫ t in Icc a b, ‖component i.castSucc u t‖ ^ 2 :=
    integral_congr_ae (heq.symm.fun_comp (fun v : F => ‖v‖ ^ 2))
  have h := norm_le_l2_energy_ae_derivative hab hf hf2 (Lp.memLp _) hd x.property
  rw [he, sqrt_integral_norm_sq, sqrt_integral_norm_sq] at h
  exact h.trans (by
    unfold traceConstant
    rw [add_mul, mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_component_le u i.castSucc) (Real.sqrt_nonneg _))
        (by positivity))
      (mul_le_mul_of_nonneg_left (norm_component_le u i.succ) (Real.sqrt_nonneg _)))

/-- Both continuous representatives satisfy a uniform one-half Hölder bound. -/
theorem norm_representative_sub_le (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b)
    (x y : Icc a b) : ‖representative hab i u y - representative hab i u x‖ ≤
      Real.sqrt |(y : ℝ) - x| * ‖u‖ := by
  obtain ⟨f, hf, heq, hd, _hf2⟩ := exists_ac_memLp_representative hab
    (Lp.memLp (component i.castSucc u)) (Lp.memLp (component i.succ u)) (weak_identity u i)
  rw [representative_eq_of_ac hab i u hf heq x, representative_eq_of_ac hab i u hf heq y]
  have h := norm_sub_le_sqrt_dist_mul_l2_ae_derivative hf (Lp.memLp _) hd x.property y.property
  rw [sqrt_integral_norm_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_component_le u i.succ) (Real.sqrt_nonneg _))

/-- The canonical value and derivative maps are bounded linear maps into the sup norm. -/
def representativeCLM (hab : a < b) (i : Fin 2) : IntervalH2 F a b →L[ℝ] C(Icc a b, F) :=
  (show IntervalH2 F a b →ₗ[ℝ] C(Icc a b, F) from
    { toFun := representative hab i
      map_add' := representative_add hab i
      map_smul' := representative_smul hab i }).mkContinuous (traceConstant a b) (fun u =>
        (ContinuousMap.norm_le _ (mul_nonneg (traceConstant_nonneg hab) (norm_nonneg u))).mpr
          (norm_representative_apply_le hab i u))

@[simp] theorem representativeCLM_apply (hab : a < b) (i : Fin 2) (u : IntervalH2 F a b) :
    representativeCLM hab i u = representative hab i u := rfl

end GiantVortex.IntervalH2Analysis
end
