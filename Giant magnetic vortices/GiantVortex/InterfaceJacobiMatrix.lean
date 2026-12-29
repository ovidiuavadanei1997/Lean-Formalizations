module

public import GiantVortex.InterfaceJacobiBasics
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Literal first-order Jacobi matrix and genuine classical reconstruction.
The finite state order is (xi,psi,xi',psi'). No flow, boundedness, endpoint
condition or selected mode is an input to the reconstruction. -/

public section

open scoped ContDiff

namespace GiantVortex.InterfaceJacobiMatrix

local notation "E" => (Fin 4 → ℝ)

/-- A genuine matrix unit on the whole four-vector carrier. -/
@[expose] noncomputable def entry (i j : Fin 4) : E →L[ℝ] E :=
  (ContinuousLinearMap.proj j : E →L[ℝ] ℝ).smulRight (Pi.single i (1 : ℝ))

/-- Every entry acts by its literal source coordinate formula. -/
theorem entry_apply (i j : Fin 4) (z : E) (k : Fin 4) :
    entry i j z k = if k = i then z j else 0 := by
  by_cases hk : k = i
  · subst k
    simp [entry]
  · simp [entry, hk]

/-- The actual unsymmetrized source matrix at every valid beta and real y.
Its coefficient functions are the already characterized canonical profiles. -/
@[expose] noncomputable def field (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) : E →L[ℝ] E :=
  entry 0 2 + entry 1 3 +
    ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) •
      entry 2 0 +
    (2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y) • entry 2 1 +
    (4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y) • entry 3 0 +
    (2 * (interfaceOrbit β).1 y ^ 2) • entry 3 1

/-- Complete literal row characterization, not a codomain-only assertion. -/
theorem field_apply (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) (z : E) :
    field β y z =
      ![z 2, z 3,
        ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) *
          z 0 + 2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * z 1,
        4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * z 0 +
          2 * (interfaceOrbit β).1 y ^ 2 * z 1] := by
  ext i
  fin_cases i <;> simp [field, entry, smul_eq_mul]

/-- Global time continuity is produced from the canonical BVP regularity;
no whole-line coefficient bound is asserted. -/
theorem continuous_field (β : Set.Ioo (0 : ℝ) 4) : Continuous (field β) := by
  have hBVP : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 (interfaceOrbit β)).mpr rfl
  have hΦ : Continuous (interfaceOrbit β).1 := hBVP.1.continuous
  have hΓ : Continuous (interfaceOrbit β).2 := hBVP.2.1.continuous
  unfold field
  fun_prop

/-- Any actual classical Jacobi pair has the exact continuous-matrix state
ODE, with genuine derivatives of all four source coordinates. -/
theorem cauchy_hasDerivAt {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceJacobiSolution β U) (y : ℝ) :
    HasDerivAt (fun t => ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t])
      (field β y (![U.1 y, U.2 y, deriv U.1 y, deriv U.2 y] : E)) y := by
  rw [field_apply]
  exact InterfaceJacobiBasics.hasDerivAt_cauchy hU y

/-- A genuine global state solution produces a global C2 Jacobi pair and
its complete actual Cauchy vector. No profile regularity is assumed. -/
theorem classical_pair_of_state (β : Set.Ioo (0 : ℝ) 4) (Z : ℝ → E)
    (hDZ : ∀ y : ℝ, HasDerivAt Z (field β y (Z y)) y) :
    InterfaceJacobiSolution β ((fun y => Z y 0), (fun y => Z y 1)) ∧
      ∀ y : ℝ,
        (![Z y 0, Z y 1, deriv (fun t => Z t 0) y, deriv (fun t => Z t 1) y] : E) = Z y := by
  have hdZ : Differentiable ℝ Z := fun y => (hDZ y).differentiableAt
  have hcZ : Continuous Z := hdZ.continuous
  have hg : Continuous (fun y => field β y (Z y)) := (continuous_field β).clm_apply hcZ
  have hd : deriv Z = fun y => field β y (Z y) := funext fun y => (hDZ y).deriv
  have hZ1 : ContDiff ℝ 1 Z := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨hdZ, hd.symm ▸ hg⟩
  have hcoord1 (i : Fin 4) : ContDiff ℝ 1 (fun y => Z y i) := contDiff_pi.mp hZ1 i
  have hcoord (y : ℝ) (i : Fin 4) :
      HasDerivAt (fun t => Z t i) (field β y (Z y) i) y :=
    hasDerivAt_pi.mp (hDZ y) i
  have hdξ : deriv (fun y => Z y 0) = fun y => Z y 2 := by
    funext y
    have h := hcoord y 0
    rw [field_apply] at h
    exact h.deriv
  have hdψ : deriv (fun y => Z y 1) = fun y => Z y 3 := by
    funext y
    have h := hcoord y 1
    rw [field_apply] at h
    exact h.deriv
  have hξ2 : ContDiff ℝ 2 (fun y => Z y 0) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨(hcoord1 0).differentiable (by decide), by norm_num, ?_⟩
    rw [hdξ]
    exact hcoord1 2
  have hψ2 : ContDiff ℝ 2 (fun y => Z y 1) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨(hcoord1 1).differentiable (by decide), by norm_num, ?_⟩
    rw [hdψ]
    exact hcoord1 3
  constructor
  · refine ⟨hξ2, hψ2, ?_, ?_⟩
    · intro y
      change deriv (deriv (fun t => Z t 0)) y = _
      rw [hdξ]
      have h := hcoord y 2
      rw [field_apply] at h
      exact h.deriv
    · intro y
      change deriv (deriv (fun t => Z t 1)) y = _
      rw [hdψ]
      have h := hcoord y 3
      rw [field_apply] at h
      exact h.deriv
  · intro y
    rw [hdξ, hdψ]
    ext i
    fin_cases i <;> rfl

end GiantVortex.InterfaceJacobiMatrix

end
