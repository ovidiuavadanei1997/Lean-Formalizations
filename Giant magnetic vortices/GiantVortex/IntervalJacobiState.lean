module

public import GiantVortex.IntervalH2Equation
public import GiantVortex.InterfaceJacobiPotential
public import GiantVortex.FiniteLinearIVPBasics
public import GiantVortex.InterfaceJacobiIVP
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The full H² weak kernel agrees on the closed window with actual classical Jacobi solutions. -/

noncomputable section
@[expose] public section
open Set
namespace GiantVortex.IntervalJacobi
open IntervalH2Analysis InterfacePotential
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {a b : ℝ}

/-- The continuous Cauchy state, clamped only to express differentiation within the interval. -/
def state (hab : a < b) (u : IntervalH2 E a b) (y : ℝ) : Fin 4 → ℝ :=
  ![extend hab (representative hab 0 u) y 0, extend hab (representative hab 0 u) y 1,
    extend hab (representative hab 1 u) y 0, extend hab (representative hab 1 u) y 1]

/-- On the actual interval this is precisely the source's Euclidean Cauchy trace. -/
theorem state_eq_trace (hab : a < b) (u : IntervalH2 E a b) (x : Icc a b) :
    WithLp.toLp 2 (state hab u x) = euclideanTrace hab x u := by
  simp only [state, extend_apply, euclideanTrace_apply]

/-- The state is continuous at both endpoints as well as in the interior. -/
theorem continuous_state (hab : a < b) (u : IntervalH2 E a b) : Continuous (state hab u) := by
  apply continuous_pi
  intro i
  fin_cases i <;> exact
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) _).continuous.comp (continuous_extend hab _)

/-- The weak equation gives the literal first-order Jacobi system on the closed interval. -/
theorem hasDerivWithinAt_state (hab : a < b) (β : Ioo (0 : ℝ) 4)
    (u : IntervalH2 E a b) (hAu : secondOrderOperator hab (window β a b) u = 0)
    (x : Icc a b) :
    HasDerivWithinAt (state hab u) (InterfaceJacobiMatrix.field β x (state hab u x)) (Icc a b) x := by
  have h0 (j : Fin 2) := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j).hasFDerivAt).comp_hasDerivWithinAt
    (x : ℝ) (hasDerivWithinAt_representative hab u x)
  have h1 (j : Fin 2) := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j).hasFDerivAt).comp_hasDerivWithinAt
    (x : ℝ) (hasDerivWithinAt_first_of_equation hab (window β a b) u hAu x)
  rw [InterfaceJacobiMatrix.field_apply]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [state, Function.comp_def] using h0 0
  · simpa [state, Function.comp_def] using h0 1
  · simpa [state, window, potential_apply, Function.comp_def] using h1 0
  · simpa [state, window, potential_apply, Function.comp_def] using h1 1

/-- A global Jacobi solution with the same Cauchy data agrees with the weak solution on the window. -/
theorem state_eq_global (hab : a < b) (β : Ioo (0 : ℝ) 4)
    (u : IntervalH2 E a b) (hAu : secondOrderOperator hab (window β a b) u = 0)
    (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : InterfaceJacobiSolution β U)
    (x : Icc a b)
    (hx : state hab u x = ![U.1 x, U.2 x, deriv U.1 x, deriv U.2 x]) :
    EqOn (state hab u) (fun t => ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t]) (Icc a b) := by
  exact LinearIVP.finite_path_unique (InterfaceJacobiMatrix.field β)
    (InterfaceJacobiMatrix.continuous_field β) a b x x.property _ _
    (continuous_state hab u).continuousOn
    (fun t ht => hasDerivWithinAt_state hab β u hAu ⟨t, ht⟩)
    (fun t _ => (InterfaceJacobiMatrix.cauchy_hasDerivAt hU t).continuousAt.continuousWithinAt)
    (fun t _ => (InterfaceJacobiMatrix.cauchy_hasDerivAt hU t).hasDerivWithinAt) hx

end GiantVortex.IntervalJacobi
end
