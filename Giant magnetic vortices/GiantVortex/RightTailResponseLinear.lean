module

public import GiantVortex.RightTailData
public import GiantVortex.ExteriorVolterraOutputUniqueness
public import GiantVortex.ExteriorBesselGreenIdentification
import Mathlib.Tactic.Ring

/-! Linearity of the actual integral response in normalized continuous
source coordinates. Equality of values on the closed ray identifies every jet. -/

noncomputable section
public section
open Set MeasureTheory GiantVortex.PairedHalfLineC2
open scoped BoundedContinuousFunction
namespace GiantVortex.RightTail

variable {K : Ioi (0 : ℝ)} {β : Ioo (0 : ℝ) 4}

/-- Undo a source weight, using the cutoff value for the coordinate below K. -/
@[expose] def force (K : Ioi (0 : ℝ)) (a : ℝ) (u : Ici (K : ℝ) →ᵇ ℝ) (t : ℝ) :=
  u ⟨max (K : ℝ) t, le_max_left _ _⟩ * Real.exp (-a*t)

theorem force_bound (a : ℝ) (u : Ici (K : ℝ) →ᵇ ℝ) :
    ContinuousOn (force K a u) (Ici (K : ℝ)) ∧
    ∀ t ∈ Ici (K : ℝ), |force K a u t| ≤ ‖u‖ * Real.exp (-a*t) := by
  refine ⟨by unfold force; fun_prop, ?_⟩
  intro t _
  rw [force, abs_mul, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm ⟨max (K : ℝ) t, le_max_left _ _⟩) (Real.exp_pos _).le

/-- Literal integrability and value of one forward response at a point. -/
@[expose] def row (k F : ℝ → ℝ) (x v : ℝ) : Prop :=
  IntegrableOn (fun t => k t * F t) (Ici x) ∧ v = ∫ t in Ici x, k t * F t

theorem row_add {k : ℝ → ℝ} {a x v w : ℝ} {u z : Ici (K : ℝ) →ᵇ ℝ}
    (hu : row k (force K a u) x v) (hz : row k (force K a z) x w) :
    v + w = ∫ t in Ici x, k t * force K a (u + z) t := by
  rw [hu.2, hz.2, ← integral_add hu.1 hz.1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
    simp only [force, BoundedContinuousFunction.add_apply, add_mul, mul_add])

theorem row_smul {k : ℝ → ℝ} {a x v : ℝ} {u : Ici (K : ℝ) →ᵇ ℝ}
    (hu : row k (force K a u) x v) (c : ℝ) :
    c * v = ∫ t in Ici x, k t * force K a (c • u) t := by
  rw [hu.2, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
    simp only [force, BoundedContinuousFunction.smul_apply, smul_eq_mul]
    ring)

theorem fields_smul (c : ℝ) (u : ExteriorC2Space β K) (y : Ici (K : ℝ)) :
    fieldG (c • u) 0 y = c * fieldG u 0 y ∧
    fieldH (c • u) 0 y = c * fieldH u 0 y :=
  ⟨mul_left_comm _ c _, mul_left_comm _ c _⟩

/-- Paired Green response in physical coordinates. -/
@[expose] def acts (r : Option ℝ) (ρ : ℝ)
    (u : (Ici (K : ℝ) →ᵇ ℝ) × (Ici (K : ℝ) →ᵇ ℝ))
    (v : ExteriorC2Space β K) : Prop :=
  ∀ y : Ici (K : ℝ),
    row (kernel r (Real.sqrt 2) 1 y) (force K (Real.sqrt 2 + ρ) u.1) y (fieldG v 0 y) ∧
    row (kernel r (Real.sqrt (2 * (β : ℝ))) 0 y)
      (force K (Real.sqrt (2 * (β : ℝ)) + ρ) u.2) y (fieldH v 0 y)

theorem lift_response (r : Option ℝ) (ρ B : ℝ)
    (h : ∀ u : (Ici (K : ℝ) →ᵇ ℝ) × (Ici (K : ℝ) →ᵇ ℝ),
      ∃ v : ExteriorC2Space β K, acts r ρ u v ∧ ‖v‖ ≤ B * ‖u‖) :
    ∃ V : ((Ici (K : ℝ) →ᵇ ℝ) × (Ici (K : ℝ) →ᵇ ℝ)) →L[ℝ] ExteriorC2Space β K,
      ∀ u, acts r ρ u (V u) ∧ ‖V u‖ ≤ B * ‖u‖ := by
  choose v hv hb using h
  let L : ((Ici (K : ℝ) →ᵇ ℝ) × (Ici (K : ℝ) →ᵇ ℝ)) →ₗ[ℝ] ExteriorC2Space β K :=
    { toFun := v
      map_add' := fun u z => exteriorC2Space_ext
        (fun y => ((hv (u+z) y).1.2.trans (row_add (hv u y).1 (hv z y).1).symm).trans
          (exterior_fields_add (v u) (v z) 0 y).1.symm)
        (fun y => ((hv (u+z) y).2.2.trans (row_add (hv u y).2 (hv z y).2).symm).trans
          (exterior_fields_add (v u) (v z) 0 y).2.symm)
      map_smul' := fun c u => exteriorC2Space_ext
        (fun y => ((hv (c • u) y).1.2.trans (row_smul (hv u y).1 c).symm).trans
          (fields_smul c (v u) y).1.symm)
        (fun y => ((hv (c • u) y).2.2.trans (row_smul (hv u y).2 c).symm).trans
          (fields_smul c (v u) y).2.symm) }
  exact ⟨L.mkContinuous B hb, fun u => ⟨hv u, hb u⟩⟩

end GiantVortex.RightTail
end
