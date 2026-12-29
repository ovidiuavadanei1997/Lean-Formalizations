module

public import GiantVortex.InterfaceJostData
public import GiantVortex.CoupledJostModeState
public import GiantVortex.InterfaceJacobiIVP
public import GiantVortex.InterfaceJacobiConjugation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual global Jacobi extension of the same guarded reconstructed state.
Only source coefficient identities and the genuinely produced closed-ray
reconstruction are needed. Endpoint derivatives come from the NEW global ODE. -/

public section

open Set MeasureTheory
open scoped BigOperators ContDiff BoundedContinuousFunction

namespace GiantVortex.InterfaceJostGlobalExtension

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)

/-- Literal Cauchy state on the whole carrier of genuine global Jacobi pairs.
This definition selects no solution and has no invalid-parameter fallback. -/
@[expose] noncomputable def cauchyState (β : P)
    (U : {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β U}) (y : ℝ) : E :=
  ![U.val.1 y,U.val.2 y,deriv U.val.1 y,deriv U.val.2 y]

theorem cauchyState_apply (β : P)
    (U : {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β U}) (y : ℝ) :
    cauchyState β U y = ![U.val.1 y,U.val.2 y,deriv U.val.1 y,deriv U.val.2 y] := rfl

/-- A genuine global pair supplies an actual ordinary derivative at EVERY
real time, including any cutoff at which it was constructed by extension. -/
theorem cauchyState_hasDerivAt (β : P)
    (U : {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β U}) (y : ℝ) :
    HasDerivAt (cauchyState β U)
      (InterfaceJacobiMatrix.field β y (cauchyState β U y)) y :=
  InterfaceJacobiMatrix.cauchy_hasDerivAt U.property y

/-- Exact actual source field from the literal Data coefficient identities.
This algebraic identity holds for every supplied position/velocity vector. -/
theorem data_field_apply {S : ℝ} (β : P) (d : CoupledJostOperator.Data S)
    (hm : d.m = InterfaceSpectralRates.mass β)
    (hQ : d.Q = InterfaceJostData.coefficientMap S β)
    (y : ℝ) (hy : S ≤ y) (u v : Fin 2 → ℝ) :
    InterfaceJacobiMatrix.field β y (![u 0,u 1,v 0,v 1] : E) =
      ![v 0,v 1,
        d.m 0 ^ 2 * u 0 + ∑ k : Fin 2, d.Q 0 k (projIci S y) * u k,
        d.m 1 ^ 2 * u 1 + ∑ k : Fin 2, d.Q 1 k (projIci S y) * u k] := by
  rw [hm,hQ,InterfaceJacobiConjugation.field_eq_free_add_remainder,
    add_apply,InterfaceJacobiConjugation.free_apply,InterfaceJacobiConjugation.remainder_apply]
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_two,InterfaceJostData.coefficientMap_apply,
      InterfaceJostData.coefficient,projIci_of_mem (a := S) (x := y) hy]

/-- The same actual reconstructed ray has a produced global classical
extension. All four cutoff jets are matched. Its ordinary global four-state
derivative has the continuous velocity/curvature jets even AT the cutoff.
Raw uniqueness ranges over EVERY global Jacobi pair with the ray values,
independently of the derivative conclusion. -/
theorem exists_global_extension_of_reconstruction {S : ℝ}
    (β : P) (d : CoupledJostOperator.Data S) (j : Fin 2)
    (F : Ici S →ᵇ (Fin 2 → ℝ))
    (hm : d.m = InterfaceSpectralRates.mass β)
    (hQ : d.Q = InterfaceJostData.coefficientMap S β)
    (hRec : CoupledJostModeState.ClosedRayReconstruction d j F) :
  let f := fun i => CoupledTailForcing.forcingAux S d.r d.Q F i
  let R := fun i x => ∫ s : ℝ in Ici x,
    Real.sinh (d.m i * (s-x)) / d.m i * f i s
  let V := fun i x => -(∫ s : ℝ in Ici x, Real.cosh (d.m i * (s-x)) * f i s)
  let c := fun i : Fin 2 => if i=j then (1 : ℝ) else 0
  let u := fun i x => c i * Real.exp (-d.m i*x) + R i x
  let v := fun i x => -(c i*d.m i) * Real.exp (-d.m i*x) + V i x
  let K := fun i x => d.m i^2*u i x + ∑ k : Fin 2, d.Q i k (projIci S x)*u k x
  ∃ U : {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β U},
    (∀ y : ℝ, S ≤ y →
      cauchyState β U y = (![u 0 y,u 1 y,v 0 y,v 1 y] : E) ∧
      deriv (cauchyState β U) y = (![v 0 y,v 1 y,K 0 y,K 1 y] : E)) ∧
    (∀ W : {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β U},
      (∀ y : ℝ, S ≤ y → cauchyState β W y = (![u 0 y,u 1 y,v 0 y,v 1 y] : E)) → W = U) := by
  let f := fun i => CoupledTailForcing.forcingAux S d.r d.Q F i
  let R := fun i x => ∫ s : ℝ in Ici x,
    Real.sinh (d.m i * (s-x)) / d.m i * f i s
  let V := fun i x => -(∫ s : ℝ in Ici x, Real.cosh (d.m i * (s-x)) * f i s)
  let c := fun i : Fin 2 => if i=j then (1 : ℝ) else 0
  let u := fun i x => c i * Real.exp (-d.m i*x) + R i x
  let v := fun i x => -(c i*d.m i) * Real.exp (-d.m i*x) + V i x
  let K := fun i x => d.m i^2*u i x + ∑ k : Fin 2, d.Q i k (projIci S x)*u k x
  let Z : ℝ → E := fun y => ![u 0 y,u 1 y,v 0 y,v 1 y]
  change ∀ i : Fin 2,
    ContinuousOn (u i) (Ici S) ∧ ContinuousOn (v i) (Ici S) ∧
      ContinuousOn (K i) (Ici S) ∧ ContDiffOn ℝ 2 (u i) (Ioi S) ∧
      (∀ y : ℝ, S < y → HasDerivAt (u i) (v i y) y ∧ HasDerivAt (v i) (K i y) y) ∧ _ at hRec
  have hc : ContinuousOn Z (Ici S) := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact (hRec 0).1
    · exact (hRec 1).1
    · exact (hRec 0).2.1
    · exact (hRec 1).2.1
  have hd : ∀ y : ℝ, S < y →
      HasDerivAt Z (InterfaceJacobiMatrix.field β y (Z y)) y := by
    intro y hy
    have hjet : HasDerivAt Z (![v 0 y,v 1 y,K 0 y,K 1 y] : E) y := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact ((hRec 0).2.2.2.2.1 y hy).1
      · exact ((hRec 1).2.2.2.2.1 y hy).1
      · exact ((hRec 0).2.2.2.2.1 y hy).2
      · exact ((hRec 1).2.2.2.2.1 y hy).2
    have hfield := data_field_apply β d hm hQ y hy.le (fun i => u i y) (fun i => v i y)
    exact hjet.congr_deriv hfield.symm
  obtain ⟨U,hU,hUnique⟩ :=
    InterfaceJacobiIVP.existsUnique_jacobi_extension_of_right_ray β S Z hc hd
  let Usol : {U : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β U} := ⟨U,hU.1⟩
  have hmatch (y : ℝ) (hy : S ≤ y) : cauchyState β Usol y = Z y := hU.2 y hy
  refine ⟨Usol,?_,?_⟩
  · intro y hy
    refine ⟨hmatch y hy,?_⟩
    calc
      deriv (cauchyState β Usol) y =
          InterfaceJacobiMatrix.field β y (cauchyState β Usol y) :=
        (cauchyState_hasDerivAt β Usol y).deriv
      _ = InterfaceJacobiMatrix.field β y (Z y) :=
        congrArg (InterfaceJacobiMatrix.field β y) (hmatch y hy)
      _ = (![v 0 y,v 1 y,K 0 y,K 1 y] : E) :=
        data_field_apply β d hm hQ y hy (fun i => u i y) (fun i => v i y)
  · intro W hW
    apply Subtype.ext
    exact hUnique W.val ⟨W.property,fun y hy => hW y hy⟩

end GiantVortex.InterfaceJostGlobalExtension

end
