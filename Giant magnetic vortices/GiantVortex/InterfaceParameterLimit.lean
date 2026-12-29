module

public import GiantVortex.InterfaceCompactLimit
public import GiantVortex.InterfaceCompactFamilies
public import GiantVortex.RealCurveCompactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open Set Filter Topology
open scoped Topology

namespace GiantVortex.InterfaceParameterLimit

private theorem state_continuous {β : Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) :
    Continuous (CHMOIVP.state U.1 U.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hU.1.continuous
  · exact hU.1.differentiable_deriv_two.continuous
  · exact hU.2.1.continuous
  · exact hU.2.1.differentiable_deriv_two.continuous

private theorem locallyUniformly_of_Icc
    {F : ℕ → ℝ → Fin 4 → ℝ} {g : ℝ → Fin 4 → ℝ}
    (h : ∀ T : ℝ, TendstoUniformlyOn F g atTop (Icc (-T) T)) :
    TendstoLocallyUniformly F g atTop := by
  intro V hV x
  refine ⟨Icc (-(|x| + 1)) (|x| + 1), ?_, h (|x| + 1) V hV⟩
  exact Icc_mem_nhds (by linarith only [neg_abs_le x])
    (by linarith only [le_abs_self x])

/-- One increasing subsequence converges to the actual canonical Cauchy
state on every compact interval. No limit or compactness witness is a premise. -/
theorem exists_subsequence_tendsto_canonical_state {b a : ℝ}
    (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) (β : Ioo (0 : ℝ) 4)
    (Us : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hbβ : ∀ n, b ≤ (βs n : ℝ))
    (hU : ∀ n, InterfaceSolution (βs n) (Us n))
    (hβ : Tendsto (fun n => (βs n : ℝ)) atTop (𝓝 (β : ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ T : ℝ,
      TendstoUniformlyOn
        (fun n => CHMOIVP.state (Us (φ n)).1 (Us (φ n)).2)
        (CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2)
        atTop (Icc (-T) T) := by
  let F : ℕ → C(ℝ, Fin 4 → ℝ) := fun n =>
    ⟨CHMOIVP.state (Us n).1 (Us n).2, state_continuous (hU n)⟩
  obtain ⟨heq, hbound⟩ := InterfaceCompactFamilies.family_ascoli_data
    βs Us b a hb hbβ ha hba hU
  obtain ⟨W, φ, hφ, hconv⟩ :=
    RealCurveCompactness.exists_strictMono_tendstoUniformlyOn_Icc F heq hbound
  have hident := InterfaceCompactLimit.canonical_state_of_uniform_limit hb ha hba
    (fun n => βs (φ n)) β (fun n => Us (φ n)) W
    (fun n => hbβ (φ n)) (fun n => hU (φ n))
    (hβ.comp hφ.tendsto_atTop) hconv
  have hfun : (W : ℝ → Fin 4 → ℝ) =
      CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 := funext hident
  refine ⟨φ, hφ, ?_⟩
  intro T
  rw [← hfun]
  exact hconv T

/-- The complete sequence converges on every compact interval. Actual Ascoli
subsequences and literal BVP closure prove uniqueness of every cluster; the
convergence of profiles and their real derivatives is not assumed. -/
theorem tendstoUniformlyOn_states_of_tendsto_parameters {b a : ℝ}
    (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) (β : Ioo (0 : ℝ) 4)
    (Us : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hbβ : ∀ n, b ≤ (βs n : ℝ))
    (hU : ∀ n, InterfaceSolution (βs n) (Us n))
    (hβ : Tendsto (fun n => (βs n : ℝ)) atTop (𝓝 (β : ℝ))) :
    ∀ T : ℝ, TendstoUniformlyOn
      (fun n => CHMOIVP.state (Us n).1 (Us n).2)
      (CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2)
      atTop (Icc (-T) T) := by
  let F : ℕ → C(ℝ, Fin 4 → ℝ) := fun n =>
    ⟨CHMOIVP.state (Us n).1 (Us n).2, state_continuous (hU n)⟩
  have hcanonical : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  let W : C(ℝ, Fin 4 → ℝ) :=
    ⟨CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2,
      state_continuous hcanonical⟩
  have hconv : Tendsto F atTop (𝓝 W) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ, _hφ, hφconv⟩ := exists_subsequence_tendsto_canonical_state hb ha hba
      (fun n => βs (ns n)) β (fun n => Us (ns n))
      (fun n => hbβ (ns n)) (fun n => hU (ns n)) (hβ.comp hns)
    refine ⟨φ, ?_⟩
    apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
    exact locallyUniformly_of_Icc hφconv
  intro T
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv
    (Icc (-T) T) (ConditionallyCompleteLinearOrder.isCompact_Icc _ _)

end GiantVortex.InterfaceParameterLimit

end
