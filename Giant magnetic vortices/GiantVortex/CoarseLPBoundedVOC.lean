module

public import GiantVortex.CoarseLPOperator
public import GiantVortex.CoarseLPScalarVOC
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Every bounded actual unweighted spectral state satisfies the literal LP
identity. Source raw boundedness is a separate produced input, not an additional
condition on the source theorem. No positive weighted membership is assumed. -/

public section

open Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.CoarseLP

local notation "E" => (Fin 4 → ℝ)

/-- The complete four-coordinate LP identity, from only the actual interior
ODE of a bounded state. All forcing convergence and the terminal limit are
produced. Derivatives at the cutoff are not assumed. -/
theorem fixedPoint_of_bounded_state_ode {Y : ℝ} (d : Data Y) (hμ : d.μ = 0)
    (v : Ici Y →ᵇ E)
    (hdf : ∀ (t : ℝ) (ht : Y < t),
      HasDerivAt (fun s : ℝ => v (projIci Y s))
        ((![ -d.m 0 * v ⟨t, ht.le⟩ 0,
              -d.m 1 * v ⟨t, ht.le⟩ 1,
               d.m 0 * v ⟨t, ht.le⟩ 2,
               d.m 1 * v ⟨t, ht.le⟩ 3] : E) +
          d.R t (v ⟨t, ht.le⟩)) t) :
    v = homogeneous d (![v ⟨Y, le_rfl⟩ 0, v ⟨Y, le_rfl⟩ 1] : Fin 2 → ℝ) +
      linearPart d v := by
  have hv : Continuous (fun t : ℝ => v (projIci Y t)) :=
    v.continuous.comp ((continuous_const.max continuous_id).subtype_mk
      (fun t => le_max_left Y t))
  have hc (i : Fin 4) : ContinuousOn (fun t : ℝ => v (projIci Y t) i) (Ici Y) :=
    ((continuous_apply i).comp hv).continuousOn
  have hb (i : Fin 4) (t : ℝ) (_ht : Y ≤ t) : |v (projIci Y t) i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (v (projIci Y t)) i).trans (v.norm_coe_le_norm _)
  have hd (t : ℝ) (ht : Y < t) (i : Fin 4) := hasDerivAt_pi.mp (hdf t ht) i
  have hs0 (t : ℝ) (ht : Y < t) :
      HasDerivAt (fun s : ℝ => v (projIci Y s) 0)
        (-d.m 0 * v (projIci Y t) 0 + forcing d v t 0) t := by
    have h := hd t ht 0
    change HasDerivAt (fun s : ℝ => v (projIci Y s) 0)
      (-d.m 0 * v ⟨t, ht.le⟩ 0 + d.R t (v ⟨t, ht.le⟩) 0) t at h
    simpa only [forcing_eq_on_ray d v t ht.le,
      projIci_of_mem (a := Y) (x := t) ht.le] using h
  have hs1 (t : ℝ) (ht : Y < t) :
      HasDerivAt (fun s : ℝ => v (projIci Y s) 1)
        (-d.m 1 * v (projIci Y t) 1 + forcing d v t 1) t := by
    have h := hd t ht 1
    change HasDerivAt (fun s : ℝ => v (projIci Y s) 1)
      (-d.m 1 * v ⟨t, ht.le⟩ 1 + d.R t (v ⟨t, ht.le⟩) 1) t at h
    simpa only [forcing_eq_on_ray d v t ht.le,
      projIci_of_mem (a := Y) (x := t) ht.le] using h
  have hu0 (t : ℝ) (ht : Y < t) :
      HasDerivAt (fun s : ℝ => v (projIci Y s) 2)
        (d.m 0 * v (projIci Y t) 2 + forcing d v t 2) t := by
    have h := hd t ht 2
    change HasDerivAt (fun s : ℝ => v (projIci Y s) 2)
      (d.m 0 * v ⟨t, ht.le⟩ 2 + d.R t (v ⟨t, ht.le⟩) 2) t at h
    simpa only [forcing_eq_on_ray d v t ht.le,
      projIci_of_mem (a := Y) (x := t) ht.le] using h
  have hu1 (t : ℝ) (ht : Y < t) :
      HasDerivAt (fun s : ℝ => v (projIci Y s) 3)
        (d.m 1 * v (projIci Y t) 3 + forcing d v t 3) t := by
    have h := hd t ht 3
    change HasDerivAt (fun s : ℝ => v (projIci Y s) 3)
      (d.m 1 * v ⟨t, ht.le⟩ 3 + d.R t (v ⟨t, ht.le⟩) 3) t at h
    simpa only [forcing_eq_on_ray d v t ht.le,
      projIci_of_mem (a := Y) (x := t) ht.le] using h
  ext y i
  have hS0 := (CoarseLPScalarVOC.finite_variation_of_constants y.property
    (hc 0) (continuousOn_forcing_coord d v 0) hs0).2
  have hS1 := (CoarseLPScalarVOC.finite_variation_of_constants y.property
    (hc 1) (continuousOn_forcing_coord d v 1) hs1).2
  have hU0 := (CoarseLPScalarVOC.unstable_variation_of_constants (rate_pos d 0)
    d.gamma_pos (mul_nonneg d.C_nonneg (norm_nonneg v)) (norm_nonneg v)
    (hc 2) (continuousOn_forcing_coord d v 2)
    (fun t ht => abs_forcing_coord_le d v 2 t ht) (hb 2) hu0 (y : ℝ) y.property).2
  have hU1 := (CoarseLPScalarVOC.unstable_variation_of_constants (rate_pos d 1)
    d.gamma_pos (mul_nonneg d.C_nonneg (norm_nonneg v)) (norm_nonneg v)
    (hc 3) (continuousOn_forcing_coord d v 3)
    (fun t ht => abs_forcing_coord_le d v 3 t ht) (hb 3) hu1 (y : ℝ) y.property).2
  rw [BoundedContinuousFunction.add_apply, homogeneous_apply, linearPart_apply]
  simp only [hμ, sub_zero, add_zero]
  fin_cases i
  · change v y 0 = Real.exp (-d.m 0 * ((y : ℝ) - Y)) * v ⟨Y, le_rfl⟩ 0 +
      ∫ s in Y..(y : ℝ), Real.exp (-d.m 0 * ((y : ℝ) - s)) * forcing d v s 0
    simpa only [projIci_of_mem (a := Y) (x := (y : ℝ)) y.property,
      projIci_of_mem (a := Y) (x := Y) le_rfl] using hS0
  · change v y 1 = Real.exp (-d.m 1 * ((y : ℝ) - Y)) * v ⟨Y, le_rfl⟩ 1 +
      ∫ s in Y..(y : ℝ), Real.exp (-d.m 1 * ((y : ℝ) - s)) * forcing d v s 1
    simpa only [projIci_of_mem (a := Y) (x := (y : ℝ)) y.property,
      projIci_of_mem (a := Y) (x := Y) le_rfl] using hS1
  · change v y 2 = (0 : ℝ) +
      -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-d.m 0 * (s - (y : ℝ))) * forcing d v s 2)
    simpa only [zero_add,projIci_of_mem (a := Y) (x := (y : ℝ)) y.property] using hU0
  · change v y 3 = (0 : ℝ) +
      -(∫ s : ℝ in Ici (y : ℝ), Real.exp (-d.m 1 * (s - (y : ℝ))) * forcing d v s 3)
    simpa only [zero_add,projIci_of_mem (a := Y) (x := (y : ℝ)) y.property] using hU1

end GiantVortex.CoarseLP

end
