module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Ordinary scalar-orbit and normalized-line algebra. Every analytic
membership and completeness fact remains an obligation of its caller. -/

public section

namespace GiantVortex.LeftlineCauchyLineAlgebraV1

/-- A set containing every multiple of a vector and containing only its
multiples is exactly its real span. -/
theorem eq_span_of_scalar_orbit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (v : E)
    (hinto : ∀ a : ℝ, a • v ∈ S)
    (honto : ∀ z ∈ S, ∃ a : ℝ, z = a • v) :
    S = (Submodule.span ℝ ({v} : Set E) : Set E) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := honto z hz
    exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
  · intro hz
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
    rw [← ha]
    exact hinto a

/-- Actual nonzero first coordinate normalizes a four-vector to first
coordinate one without changing its span; that span has dimension one. -/
theorem normalized_state_span_and_finrank (v : Fin 4 → ℝ) (hv : v 0 ≠ 0) :
    let ell : Fin 4 → ℝ := fun i => v i / v 0
    ell 0 = 1 ∧
      Submodule.span ℝ ({ell} : Set (Fin 4 → ℝ)) =
        Submodule.span ℝ ({v} : Set (Fin 4 → ℝ)) ∧
      Module.finrank ℝ (Submodule.span ℝ ({ell} : Set (Fin 4 → ℝ))) = 1 := by
  let ell : Fin 4 → ℝ := fun i => v i / v 0
  have hfirst : ell 0 = 1 := div_self hv
  have hel : ell = (v 0)⁻¹ • v := by
    ext i
    change v i / v 0 = (v 0)⁻¹ * v i
    exact div_eq_inv_mul _ _
  have heq : Submodule.span ℝ ({ell} : Set (Fin 4 → ℝ)) =
      Submodule.span ℝ ({v} : Set (Fin 4 → ℝ)) := by
    rw [hel]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hv)) v
  have hne : ell ≠ 0 := by
    intro hz
    have h := congrArg (fun z : Fin 4 → ℝ => z 0) hz
    have : (1 : ℝ) = 0 := hfirst.symm.trans h
    exact one_ne_zero this
  exact ⟨hfirst, heq, finrank_span_singleton hne⟩

end GiantVortex.LeftlineCauchyLineAlgebraV1

end
