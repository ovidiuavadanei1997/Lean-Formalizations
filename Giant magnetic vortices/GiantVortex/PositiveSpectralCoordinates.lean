module

public import GiantVortex.InterfaceJacobiMatrix
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Literal positive-mass stable and unstable coordinates in the physical
state order (x1,x2,p1,p2). Coincident masses are allowed throughout. -/

public section

namespace GiantVortex.PositiveSpectralCoordinates

local notation "E" => (Fin 4 → ℝ)
local notation "Rates" => (Fin 2 → Set.Ioi (0 : ℝ))

open InterfaceJacobiMatrix

/-- The four literal columns are (1,0,-m0,0),(0,1,0,-m1),
(1,0,m0,0),(0,1,0,m1), on the entire positive-mass carrier. -/
@[expose] noncomputable def basis (m : Rates) : E →L[ℝ] E :=
  entry 0 0 + entry 1 1 + entry 0 2 + entry 1 3 +
    (-(m 0 : ℝ)) • entry 2 0 + (-(m 1 : ℝ)) • entry 3 1 +
    (m 0 : ℝ) • entry 2 2 + (m 1 : ℝ) • entry 3 3

/-- Every source vector has the literal four-column image. -/
theorem basis_apply (m : Rates) (z : E) :
    basis m z = ![z 0 + z 2,z 1 + z 3,
      (m 0 : ℝ) * (z 2 - z 0),(m 1 : ℝ) * (z 3 - z 1)] := by
  ext i
  fin_cases i <;> simp [basis, entry, smul_eq_mul] <;> ring

/-- The inverse is the explicit half-sum/half-difference formula; its
only denominators are the actual strictly positive masses. -/
@[expose] noncomputable def inverseBasis (m : Rates) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (entry 0 0 + entry 1 1 + entry 2 0 + entry 3 1) +
    (-(1 / (2 * (m 0 : ℝ)))) • entry 0 2 +
    (-(1 / (2 * (m 1 : ℝ)))) • entry 1 3 +
    (1 / (2 * (m 0 : ℝ))) • entry 2 2 +
    (1 / (2 * (m 1 : ℝ))) • entry 3 3

/-- Complete inverse application equation at every vector. -/
theorem inverseBasis_apply (m : Rates) (z : E) :
    inverseBasis m z = ![(z 0 - z 2 / (m 0 : ℝ)) / 2,
      (z 1 - z 3 / (m 1 : ℝ)) / 2,
      (z 0 + z 2 / (m 0 : ℝ)) / 2,
      (z 1 + z 3 / (m 1 : ℝ)) / 2] := by
  ext i
  fin_cases i <;> simp [inverseBasis, entry, smul_eq_mul] <;> ring

/-- The explicit inverse is a left inverse on the full four-vector space. -/
theorem inverseBasis_basis (m : Rates) (z : E) : inverseBasis m (basis m z) = z := by
  ext i
  fin_cases i <;> simp [inverseBasis_apply,basis_apply] <;>
    field_simp [ne_of_gt (m 0).property,ne_of_gt (m 1).property] <;> ring

/-- It is also a right inverse, without any distinct-mass premise. -/
theorem basis_inverseBasis (m : Rates) (z : E) : basis m (inverseBasis m z) = z := by
  ext i
  fin_cases i <;> simp [inverseBasis_apply,basis_apply] <;>
    field_simp [ne_of_gt (m 0).property,ne_of_gt (m 1).property] <;> ring

/-- An actual continuous linear equivalence, constructed from the proved
literal inverse laws, with no selected solutions or supplied inverse. -/
@[expose] noncomputable def coordinates (m : Rates) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (basis m) (inverseBasis m)
    (inverseBasis_basis m) (basis_inverseBasis m)

/-- Complete forward and inverse equations of the bundled equivalence. -/
theorem coordinates_apply (m : Rates) (z : E) :
    coordinates m z = basis m z ∧ (coordinates m).symm z = inverseBasis m z :=
  ⟨rfl,rfl⟩

/-- Continuous dependence of the literal forward matrix on both positive masses. -/
theorem continuous_basis : Continuous (basis : Rates → E →L[ℝ] E) := by
  unfold basis
  fun_prop

/-- Actual inverse continuity uses only mass positivity, including at equal masses. -/
theorem continuous_inverseBasis : Continuous (inverseBasis : Rates → E →L[ℝ] E) := by
  have h0 : Continuous (fun m : Rates => (m 0 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 0)
  have h1 : Continuous (fun m : Rates => (m 1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 1)
  have hi0 : Continuous (fun m : Rates => 1 / (2 * (m 0 : ℝ))) :=
    continuous_const.div (continuous_const.mul h0)
      (fun m => mul_ne_zero two_ne_zero (ne_of_gt (m 0).property))
  have hi1 : Continuous (fun m : Rates => 1 / (2 * (m 1 : ℝ))) :=
    continuous_const.div (continuous_const.mul h1)
      (fun m => mul_ne_zero two_ne_zero (ne_of_gt (m 1).property))
  unfold inverseBasis
  fun_prop

/-- Compact positive mass sets produce a genuine common positive operator
bound for both literal matrices. Empty compact sets are allowed. -/
theorem exists_uniform_matrix_bound (J : Set Rates) (hJ : IsCompact J) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ J, ‖basis m‖ + ‖inverseBasis m‖ ≤ C := by
  have h := hJ.bddAbove_image (continuous_basis.norm.add continuous_inverseBasis.norm).continuousOn
  obtain ⟨C,hC⟩ := h
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro m hm
  exact (hC (Set.mem_image_of_mem _ hm)).trans (le_max_right _ _)

end GiantVortex.PositiveSpectralCoordinates

end
