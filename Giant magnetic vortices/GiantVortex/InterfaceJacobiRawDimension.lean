module

public import GiantVortex.InterfaceJacobiRawTrace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Numeric dimension of the entire raw ray module, derived from its
actual source-produced stable-trace bijection. No basis, finiteness or
dimension is a premise of the source-only uniform theorem. -/

public section

open Set

namespace GiantVortex.InterfaceJacobiRawDimension

open InterfaceJacobiRawRay InterfaceJacobiRawTrace

local notation "P" => Ioo (0 : ℝ) 4
local notation "S2" => (Fin 2 → ℝ)

/-- Genuine linear equivalence supplied with the actual trace's bijectivity.
This conditional auxiliary construction has no fallback or selected mode. -/
@[expose] noncomputable def stableTraceEquiv (β : P) (Y : ℝ)
    (h : Function.Bijective (stableTrace β Y)) : rawRay β Y ≃ₗ[ℝ] S2 :=
  LinearEquiv.ofBijective (stableTrace β Y) h

theorem stableTraceEquiv_apply (β : P) (Y : ℝ)
    (h : Function.Bijective (stableTrace β Y)) (Z : rawRay β Y) :
    stableTraceEquiv β Y h Z = stableTrace β Y Z := rfl

/-- Complete characterization of the unique inverse on its whole carrier,
with no normalization, decay or reconstruction condition on a competitor. -/
theorem stableTraceEquiv_symm_apply_iff (β : P) (Y : ℝ)
    (h : Function.Bijective (stableTrace β Y)) (u : S2) (Z : rawRay β Y) :
    (stableTraceEquiv β Y h).symm u = Z ↔ stableTrace β Y Z = u := by
  let e := stableTraceEquiv β Y h
  change e.symm u = Z ↔ e Z = u
  constructor
  · intro heq
    rw [← heq]
    exact e.apply_symm_apply u
  · intro heq
    rw [← heq]
    exact e.symm_apply_apply Z

/-- Finiteness and the numeral two are consequences of the actual trace
equivalence, with no finite-dimensional instance assumed for the raw space. -/
theorem raw_finiteDimensional_and_finrank_of_bijective (β : P) (Y : ℝ)
    (h : Function.Bijective (stableTrace β Y)) :
    FiniteDimensional ℝ (rawRay β Y) ∧ Module.finrank ℝ (rawRay β Y) = 2 := by
  let e : rawRay β Y ≃ₗ[ℝ] S2 := stableTraceEquiv β Y h
  have hfinite : FiniteDimensional ℝ (rawRay β Y) := e.symm.finiteDimensional
  exact ⟨hfinite, e.finrank_eq.trans (Module.finrank_fin_fun ℝ)⟩

/-- Source-only common cutoff before every parameter and later ray, with
actual trace bijection, derived finiteness and numeric dimension two. -/
theorem exists_uniform_raw_dimension (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ YLP : ℝ, 1 ≤ YLP ∧ ∀ β ∈ J, ∀ Y : ℝ, YLP ≤ Y →
      Function.Bijective (stableTrace β Y) ∧
      FiniteDimensional ℝ (rawRay β Y) ∧ Module.finrank ℝ (rawRay β Y) = 2 := by
  obtain ⟨YLP, hYLP, hbij⟩ := exists_uniform_bijective_stableTrace J hJ
  exact ⟨YLP, hYLP, fun β hβ Y hY =>
    ⟨hbij β hβ Y hY, raw_finiteDimensional_and_finrank_of_bijective β Y (hbij β hβ Y hY)⟩⟩

end GiantVortex.InterfaceJacobiRawDimension

end
