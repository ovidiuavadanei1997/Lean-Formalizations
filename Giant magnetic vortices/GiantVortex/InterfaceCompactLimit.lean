module

public import GiantVortex.InterfaceStateRegularity
public import GiantVortex.InterfaceTailLimit
public import GiantVortex.CHMOIVP
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

open Set Filter Topology
open scoped Topology

namespace GiantVortex.InterfaceCompactLimit

/-- A compact-interval uniform limit of actual normalized interface states
is the Cauchy state of a literal interface BVP at the limiting coefficient.
All target regularity, both ODEs, and all four endpoints are conclusions. -/
theorem solution_of_uniform_state_limit {b a : ℝ}
    (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) (β : Ioo (0 : ℝ) 4)
    (Us : ℕ → (ℝ → ℝ) × (ℝ → ℝ)) (W : C(ℝ, Fin 4 → ℝ))
    (hbβ : ∀ n, b ≤ (βs n : ℝ))
    (hU : ∀ n, InterfaceSolution (βs n) (Us n))
    (hβ : Tendsto (fun n => (βs n : ℝ)) atTop (𝓝 (β : ℝ)))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => CHMOIVP.state (Us n).1 (Us n).2)
      (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T)) :
    InterfaceSolution β ((fun x => W x 0), (fun x => W x 2)) ∧
      ∀ x : ℝ, CHMOIVP.state (fun t => W t 0) (fun t => W t 2) x = W x := by
  have hstateCont (n : ℕ) : Continuous (CHMOIVP.state (Us n).1 (Us n).2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (Us n).1
      exact (hU n).1.continuous
    · change Continuous (deriv (Us n).1)
      exact (hU n).1.differentiable_deriv_two.continuous
    · change Continuous (Us n).2
      exact (hU n).2.1.continuous
    · change Continuous (deriv (Us n).2)
      exact (hU n).2.1.differentiable_deriv_two.continuous
  let Wn : ℕ → C(ℝ, Fin 4 → ℝ) := fun n =>
    ⟨CHMOIVP.state (Us n).1 (Us n).2, hstateCont n⟩
  have hstateODE (n : ℕ) (x : ℝ) :
      HasDerivAt (Wn n : ℝ → Fin 4 → ℝ)
        ![Wn n x 1,
          (Wn n x 2) ^ 2 * Wn n x 0 + (βs n : ℝ) * Wn n x 0 * ((Wn n x 0) ^ 2 - 1),
          Wn n x 3, 2 * Wn n x 2 * (Wn n x 0) ^ 2] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (Us n).1 (deriv (Us n).1 x) x
      exact ((hU n).1.differentiable (by norm_num) x).hasDerivAt
    · change HasDerivAt (deriv (Us n).1)
        ((Us n).2 x ^ 2 * (Us n).1 x +
          (βs n : ℝ) * (Us n).1 x * ((Us n).1 x ^ 2 - 1)) x
      rw [← (hU n).2.2.1 x]
      exact ((hU n).1.differentiable_deriv_two x).hasDerivAt
    · change HasDerivAt (Us n).2 (deriv (Us n).2 x) x
      exact ((hU n).2.1.differentiable (by norm_num) x).hasDerivAt
    · change HasDerivAt (deriv (Us n).2) (2 * (Us n).2 x * (Us n).1 x ^ 2) x
      rw [← (hU n).2.2.2.1 x]
      exact ((hU n).2.1.differentiable_deriv_two x).hasDerivAt
  have hWn : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => (Wn n : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ)
      atTop (Icc (-T) T) := by
    intro T
    exact hW T
  have hlimitODE := InterfaceStateLimit.hasDerivAt_interface_of_tendstoUniformlyOn_Icc
    (fun n => (βs n : ℝ)) (β : ℝ) Wn W hβ hWn hstateODE
  obtain ⟨hΦ, hΓ, hvel, hode⟩ :=
    InterfaceStateRegularity.profiles_of_interface_state (β : ℝ)
      (W : ℝ → Fin 4 → ℝ) hlimitODE
  have hpoint (y : ℝ) : Tendsto
      (fun n => CHMOIVP.state (Us n).1 (Us n).2 y) atTop (𝓝 (W y)) :=
    (hW |y|).tendsto_at ⟨neg_abs_le y, le_abs_self y⟩
  have hΦpoint (y : ℝ) : Tendsto (fun n => (Us n).1 y) atTop (𝓝 (W y 0)) := by
    simpa only [CHMOIVP.state, Matrix.cons_val_zero] using (hpoint y).apply_nhds 0
  have hΓpoint (y : ℝ) : Tendsto (fun n => (Us n).2 y) atTop (𝓝 (W y 2)) := by
    simpa only [CHMOIVP.state, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      using (hpoint y).apply_nhds 2
  obtain ⟨hΦleft, hΓleft, hΦright, hΓright⟩ :=
    InterfaceTailLimit.endpoints_of_pointwise_limit hb ha hba βs β Us
      (fun x => W x 0) (fun x => W x 2) hbβ hU hβ hΦpoint hΓpoint
  refine ⟨⟨hΦ, hΓ, fun x => (hode x).1, fun x => (hode x).2,
    hΦleft, hΓleft, hΦright, hΓright⟩, ?_⟩
  intro x
  ext i
  fin_cases i
  · rfl
  · change deriv (fun t => W t 0) x = W x 1
    exact (hvel x).1
  · rfl
  · change deriv (fun t => W t 2) x = W x 3
    exact (hvel x).2

theorem canonical_state_of_uniform_limit {b a : ℝ}
    (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) (β : Ioo (0 : ℝ) 4)
    (Us : ℕ → (ℝ → ℝ) × (ℝ → ℝ)) (W : C(ℝ, Fin 4 → ℝ))
    (hbβ : ∀ n, b ≤ (βs n : ℝ))
    (hU : ∀ n, InterfaceSolution (βs n) (Us n))
    (hβ : Tendsto (fun n => (βs n : ℝ)) atTop (𝓝 (β : ℝ)))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => CHMOIVP.state (Us n).1 (Us n).2)
      (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T)) :
    ∀ x : ℝ, W x = CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 x := by
  obtain ⟨hsolution, hsame⟩ :=
    solution_of_uniform_state_limit hb ha hba βs β Us W hbβ hU hβ hW
  have hpair : ((fun x => W x 0), (fun x => W x 2)) = interfaceOrbit β :=
    ((interfaceOrbit_characterization β).1 _).mp hsolution
  have hΦ : (fun x => W x 0) = (interfaceOrbit β).1 := congrArg Prod.fst hpair
  have hΓ : (fun x => W x 2) = (interfaceOrbit β).2 := congrArg Prod.snd hpair
  intro x
  calc
    W x = CHMOIVP.state (fun t => W t 0) (fun t => W t 2) x := (hsame x).symm
    _ = CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 x := by rw [hΦ, hΓ]

end GiantVortex.InterfaceCompactLimit

end
