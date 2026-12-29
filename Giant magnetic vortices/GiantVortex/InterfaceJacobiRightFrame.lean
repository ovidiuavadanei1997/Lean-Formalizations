module

public import GiantVortex.InterfaceJacobiCauchyImage
public import GiantVortex.InterfaceJacobiBasics
public import GiantVortex.InterfaceJostGlobalExtension
public import GiantVortex.GlobalLinearIVP
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Conditional finite-dimensional algebra and genuine global continuation.
No mode is selected and no source theorem is asserted from assumed outputs. -/

public section

open Set Filter
open scoped Topology BigOperators

namespace GiantVortex.InterfaceJacobiRightFrame

open InterfaceJacobiCauchyImage InterfaceJacobiBasics InterfaceJostGlobalExtension

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)

/-- The two literal bundle presentations have exactly the same raw carrier. -/
theorem cauchyRange_eq_rightDataSubmodule (β : P) (Y : ℝ) :
    cauchyRange β Y = rightDataSubmodule β Y := by
  apply SetLike.coe_injective
  exact cauchyRange_eq_interfaceRightData β Y

/-- Two independent actual raw vectors span the entire raw plane once its
numeric dimension has been produced. This lemma is explicitly conditional. -/
theorem span_eq_rightData_of_finrank (β : P) (Y : ℝ) (v : Fin 2 → E)
    (hv : ∀ i : Fin 2, v i ∈ interfaceRightData β Y)
    (hi : LinearIndependent ℝ v) (hd : Module.finrank ℝ (cauchyRange β Y) = 2) :
    (Submodule.span ℝ (range v) : Set E) = interfaceRightData β Y ∧
      Module.finrank ℝ (Submodule.span ℝ (range v)) = 2 := by
  have hle : Submodule.span ℝ (range v) ≤ cauchyRange β Y := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    change v i ∈ (cauchyRange β Y : Set E)
    rw [cauchyRange_eq_interfaceRightData]
    exact hv i
  have hdim : Module.finrank ℝ (Submodule.span ℝ (range v)) = 2 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hi
  have heq : Submodule.span ℝ (range v) = cauchyRange β Y :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hd.symm)
  exact ⟨(congrArg (fun W : Submodule ℝ E => (W : Set E)) heq).trans
    (cauchyRange_eq_interfaceRightData β Y), hdim⟩

/-- Every literal raw Cauchy datum has unique real coefficients in a supplied
independent raw frame. No restricted constructed class replaces that datum. -/
theorem existsUnique_cauchy_coefficients (β : P) (Y : ℝ) (v : Fin 2 → E)
    (hv : ∀ i : Fin 2, v i ∈ interfaceRightData β Y)
    (hi : LinearIndependent ℝ v) (hd : Module.finrank ℝ (cauchyRange β Y) = 2)
    (z : E) (hz : z ∈ interfaceRightData β Y) :
    ∃! a : Fin 2 → ℝ, ∑ i : Fin 2, a i • v i = z := by
  have hs := (span_eq_rightData_of_finrank β Y v hv hi hd).1
  have hzspan : z ∈ Submodule.span ℝ (range v) := by
    change z ∈ (Submodule.span ℝ (range v) : Set E)
    rw [hs]
    exact hz
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzspan
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply hi.fintypeLinearCombination_injective
  simpa only [Fintype.linearCombination_apply] using hb.trans ha.symm

/-- Equality of actual Cauchy states at one time extends to every real time
by unrestricted global IVP uniqueness. No ray/global bound enters. -/
theorem global_combination_of_initial (β : P)
    (U : Fin 2 → {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β V})
    (W : {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β V})
    (Y : ℝ) (a : Fin 2 → ℝ)
    (hinit : cauchyState β W Y = ∑ i : Fin 2, a i • cauchyState β (U i) Y) :
    ∀ y : ℝ, cauchyState β W y = ∑ i : Fin 2, a i • cauchyState β (U i) y := by
  let Z : ℝ → E := fun y => a 0 • cauchyState β (U 0) y + a 1 • cauchyState β (U 1) y
  have hDZ (y : ℝ) : HasDerivAt Z (InterfaceJacobiMatrix.field β y (Z y)) y := by
    have h := ((cauchyState_hasDerivAt β (U 0) y).const_smul (a 0)).fun_add
      ((cauchyState_hasDerivAt β (U 1) y).const_smul (a 1))
    apply h.congr_deriv
    simp only [Z, map_add, map_smul]
  obtain ⟨F, _, hUnique⟩ := LinearIVP.existsUnique_global_linear_ivp
    (InterfaceJacobiMatrix.field β) (InterfaceJacobiMatrix.continuous_field β)
    Y (cauchyState β W Y)
  have hWF : cauchyState β W = F := hUnique _ ⟨rfl, cauchyState_hasDerivAt β W⟩
  have hZF : Z = F := hUnique Z ⟨by simpa only [Z, Fin.sum_univ_two] using hinit.symm, hDZ⟩
  intro y
  have h := congrFun (hWF.trans hZF.symm) y
  simpa only [Z, Fin.sum_univ_two] using h

/-- Every genuine global raw competitor has unique coefficients as a WHOLE
Cauchy-state function. The frame/dimension hypotheses are honest conditional
inputs; the later source-only assembly must actually discharge them. -/
theorem existsUnique_global_raw_coefficients (β : P) (Y : ℝ)
    (U : Fin 2 → {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β V})
    (hU : ∀ i : Fin 2, Tendsto (U i).val.1 atTop (𝓝 0) ∧ Tendsto (U i).val.2 atTop (𝓝 0))
    (hi : LinearIndependent ℝ (fun i : Fin 2 => cauchyState β (U i) Y))
    (hd : Module.finrank ℝ (cauchyRange β Y) = 2)
    (W : {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β V})
    (hW : Tendsto W.val.1 atTop (𝓝 0) ∧ Tendsto W.val.2 atTop (𝓝 0)) :
    ∃! a : Fin 2 → ℝ,
      ∀ y : ℝ, cauchyState β W y = ∑ i : Fin 2, a i • cauchyState β (U i) y := by
  have hmem (i : Fin 2) : cauchyState β (U i) Y ∈ interfaceRightData β Y :=
    ⟨(U i).val, (U i).property, (hU i).1, (hU i).2, rfl⟩
  have hWmem : cauchyState β W Y ∈ interfaceRightData β Y :=
    ⟨W.val, W.property, hW.1, hW.2, rfl⟩
  obtain ⟨a, ha, hUnique⟩ := existsUnique_cauchy_coefficients β Y
    (fun i => cauchyState β (U i) Y) hmem hi hd (cauchyState β W Y) hWmem
  refine ⟨a, global_combination_of_initial β U W Y a ha.symm, ?_⟩
  intro b hb
  exact hUnique b (hb Y).symm

end GiantVortex.InterfaceJacobiRightFrame

end
