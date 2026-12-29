module

public import GiantVortex.InterfaceStateLimit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! Regularity recovery for the literal interface state equation.

Regularity recovery for the literal interface state equation. The state order
is (Φ, Φ′, Γ, Γ′), exactly as in InterfaceStateLimit, while its scalar and
gauge accelerations are respectively Γ²Φ + βΦ(Φ²−1) and 2ΓΦ². In particular,
the scaled CHMO field is not used.

An actual global HasDerivAt state equation supplies continuity of W. Its
literal polynomial right-hand side is therefore continuous, so W is C¹.
The zero and second coordinates have derivatives equal to coordinates one
and three, which are C¹; hence the two actual profiles are C². Differentiating
these exact velocity identities and using the first and third coordinate
equations gives both literal second-order equations. This assumes neither
profile regularity nor derivative convergence, field regularity, endpoints,
signs, or any extra compactness/classification input.
-/

public section

open scoped ContDiff

namespace GiantVortex.InterfaceStateRegularity

/-- An actual integral curve of the literal four-coordinate interface field
has C² profiles, the exact velocity coordinates, and both literal interface
equations. Continuity of the state follows from the actual differential
equation and is not a separate premise. -/
theorem profiles_of_interface_state (β : ℝ) (W : ℝ → (Fin 4 → ℝ))
    (hode : ∀ x : ℝ, HasDerivAt W
      ![W x 1, (W x 2) ^ 2 * W x 0 + β * W x 0 * ((W x 0) ^ 2 - 1),
        W x 3, 2 * W x 2 * (W x 0) ^ 2] x) :
    ContDiff ℝ 2 (fun x => W x 0) ∧ ContDiff ℝ 2 (fun x => W x 2) ∧
      (∀ x : ℝ, deriv (fun t => W t 0) x = W x 1 ∧
        deriv (fun t => W t 2) x = W x 3) ∧
      ∀ x : ℝ,
        deriv (deriv (fun t => W t 0)) x =
          (W x 2) ^ 2 * W x 0 + β * W x 0 * ((W x 0) ^ 2 - 1) ∧
        deriv (deriv (fun t => W t 2)) x = 2 * W x 2 * (W x 0) ^ 2 := by
  have hcont : Continuous W :=
    continuous_iff_continuousAt.mpr fun x => (hode x).continuousAt
  have hd : deriv W = fun x =>
      ![W x 1, (W x 2) ^ 2 * W x 0 + β * W x 0 * ((W x 0) ^ 2 - 1),
        W x 3, 2 * W x 2 * (W x 0) ^ 2] :=
    funext fun x => (hode x).deriv
  have hfieldcont : Continuous (fun x : ℝ =>
      ![W x 1, (W x 2) ^ 2 * W x 0 + β * W x 0 * ((W x 0) ^ 2 - 1),
        W x 3, 2 * W x 2 * (W x 0) ^ 2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : ℝ => W x 1)
      fun_prop
    · change Continuous (fun x : ℝ =>
        (W x 2) ^ 2 * W x 0 + β * W x 0 * ((W x 0) ^ 2 - 1))
      fun_prop
    · change Continuous (fun x : ℝ => W x 3)
      fun_prop
    · change Continuous (fun x : ℝ => 2 * W x 2 * (W x 0) ^ 2)
      fun_prop
  have hC1 : ContDiff ℝ 1 W := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hode x).differentiableAt, by rw [hd]; exact hfieldcont⟩
  have hcoord (i : Fin 4) (x : ℝ) := hasDerivAt_pi.mp (hode x) i
  have hΦderiv : deriv (fun x => W x 0) = fun x => W x 1 :=
    funext fun x => (hcoord 0 x).deriv
  have hΓderiv : deriv (fun x => W x 2) = fun x => W x 3 :=
    funext fun x => (hcoord 2 x).deriv
  have hΦC2 : ContDiff ℝ 2 (fun x => W x 0) := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hcoord 0 x).differentiableAt, by simp, ?_⟩
    rw [hΦderiv]
    exact contDiff_pi.mp hC1 1
  have hΓC2 : ContDiff ℝ 2 (fun x => W x 2) := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hcoord 2 x).differentiableAt, by simp, ?_⟩
    rw [hΓderiv]
    exact contDiff_pi.mp hC1 3
  refine ⟨hΦC2, hΓC2, fun x => ⟨congrFun hΦderiv x, congrFun hΓderiv x⟩, ?_⟩
  intro x
  rw [hΦderiv, hΓderiv]
  exact ⟨(hcoord 1 x).deriv, (hcoord 3 x).deriv⟩

end GiantVortex.InterfaceStateRegularity

end
