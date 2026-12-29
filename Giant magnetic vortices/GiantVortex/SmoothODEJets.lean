module

public import GiantVortex.InterfaceStateLimit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

public section

open Set Filter Topology
open scoped Topology ContDiff

namespace GiantVortex.SmoothODEJets

/-- Literal differential jets on the entire real parameter/state carrier. -/
@[expose] noncomputable def jet
    (F : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    ℕ → ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)
  | 0 => fun z => z.2
  | k + 1 => fun z => fderiv ℝ (jet F k) z (0, F z)

/-- Every literal jet of a smooth actual field is smooth jointly in the
parameter and state. Field regularity is the only analytic input. -/
theorem contDiff_infty_jet
    (F : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hF : ContDiff ℝ ∞ F) (k : ℕ) : ContDiff ℝ ∞ (jet F k) := by
  induction k with
  | zero =>
    change ContDiff ℝ ∞ (fun z : ℝ × (Fin 4 → ℝ) => z.2)
    exact contDiff_snd
  | succ k ih =>
    change ContDiff ℝ ∞ (fun z => fderiv ℝ (jet F k) z (0, F z))
    have hd : ContDiff ℝ ∞ (fderiv ℝ (jet F k)) :=
      ih.fderiv_right (by simp)
    have hv : ContDiff ℝ ∞ (fun z : ℝ × (Fin 4 → ℝ) => ((0 : ℝ), F z)) :=
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × (Fin 4 → ℝ) => (0 : ℝ))).prodMk hF
    exact hd.clm_apply hv

/-- Iterated derivatives of every supplied actual integral curve equal the
literal jets, with no smoothness or continuity premise on that curve. -/
theorem iteratedDeriv_eq_jet
    (F : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hF : ContDiff ℝ ∞ F)
    (β : ℝ) (W : ℝ → (Fin 4 → ℝ))
    (hW : ∀ t : ℝ, HasDerivAt W (F (β, W t)) t) :
    ∀ k : ℕ, ∀ t : ℝ, iteratedDeriv k W t = jet F k (β, W t) := by
  intro k
  induction k with
  | zero =>
    intro t
    rw [iteratedDeriv_zero]
    rfl
  | succ k ih =>
    have heq : iteratedDeriv k W = fun t => jet F k (β, W t) := funext ih
    intro t
    rw [iteratedDeriv_succ, heq]
    have hpath : HasDerivAt (fun s : ℝ => (β, W s)) (0, F (β, W t)) t :=
      (hasDerivAt_const t β).prodMk (hW t)
    have hJ : HasFDerivAt (jet F k) (fderiv ℝ (jet F k) (β, W t)) (β, W t) :=
      ((contDiff_infty_jet F hF k).differentiable (by simp) (β, W t)).hasFDerivAt
    change deriv (fun s => jet F k (β, W s)) t =
      fderiv ℝ (jet F k) (β, W t) (0, F (β, W t))
    simpa only [Function.comp_def] using (hJ.comp_hasDerivAt t hpath).deriv

private theorem locallyUniformly_of_Icc
    {Wn : ℕ → ℝ → Fin 4 → ℝ} {W : ℝ → Fin 4 → ℝ}
    (h : ∀ T : ℝ, TendstoUniformlyOn Wn W atTop (Icc (-T) T)) :
    TendstoLocallyUniformly Wn W atTop := by
  intro V hV x
  refine ⟨Icc (-(|x| + 1)) (|x| + 1), ?_, h (|x| + 1) V hV⟩
  exact Icc_mem_nhds (by linarith only [neg_abs_le x])
    (by linarith only [le_abs_self x])

/-- Compact-interval convergence of actual state curves and their frozen
parameters implies convergence of every derivative order on every compact
interval. The limit differential equation is produced, not assumed. -/
theorem tendstoUniformlyOn_iteratedDeriv_of_state_limit
    (F : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hF : ContDiff ℝ ∞ F)
    (βs : ℕ → ℝ) (β : ℝ)
    (Wn : ℕ → C(ℝ, Fin 4 → ℝ)) (W : C(ℝ, Fin 4 → ℝ))
    (hβ : Tendsto βs atTop (𝓝 β))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => (Wn n : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ)
      atTop (Icc (-T) T))
    (hode : ∀ n : ℕ, ∀ t : ℝ,
      HasDerivAt (Wn n : ℝ → Fin 4 → ℝ) (F (βs n, Wn n t)) t) :
    ∀ k : ℕ, ∀ T : ℝ, TendstoUniformlyOn
      (fun n => iteratedDeriv k (Wn n : ℝ → Fin 4 → ℝ))
      (iteratedDeriv k (W : ℝ → Fin 4 → ℝ)) atTop (Icc (-T) T) := by
  have hlimitODE := InterfaceStateLimit.hasDerivAt_of_continuous_field_limit
    F hF.continuous βs β Wn W hβ hW hode
  have hWloc : TendstoLocallyUniformly
      (fun n => (Wn n : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ) atTop :=
    locallyUniformly_of_Icc hW
  have hβloc : TendstoLocallyUniformly (fun n (_ : ℝ) => βs n)
      (fun _ : ℝ => β) atTop :=
    hβ.tendstoUniformly_const.tendstoLocallyUniformly
  let Pn : ℕ → C(ℝ, ℝ × (Fin 4 → ℝ)) := fun n =>
    ⟨fun t => (βs n, Wn n t), continuous_const.prodMk (Wn n).continuous⟩
  let P : C(ℝ, ℝ × (Fin 4 → ℝ)) :=
    ⟨fun t => (β, W t), continuous_const.prodMk W.continuous⟩
  have hP : Tendsto Pn atTop (𝓝 P) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly (hβloc.prodMk hWloc)
  intro k T
  let Jc : C(ℝ × (Fin 4 → ℝ), Fin 4 → ℝ) :=
    ⟨jet F k, (contDiff_infty_jet F hF k).continuous⟩
  have hJ : Tendsto (fun n => Jc.comp (Pn n)) atTop (𝓝 (Jc.comp P)) :=
    ((ContinuousMap.continuous_postcomp Jc).tendsto P).comp hP
  have hJU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hJ
    (Icc (-T) T) (ConditionallyCompleteLinearOrder.isCompact_Icc (-T) T)
  change TendstoUniformlyOn
    (fun n t => jet F k (βs n, Wn n t)) (fun t => jet F k (β, W t))
    atTop (Icc (-T) T) at hJU
  have heqn (n : ℕ) : iteratedDeriv k (Wn n : ℝ → Fin 4 → ℝ) =
      fun t => jet F k (βs n, Wn n t) :=
    funext (iteratedDeriv_eq_jet F hF (βs n) (Wn n : ℝ → Fin 4 → ℝ) (hode n) k)
  have heq : iteratedDeriv k (W : ℝ → Fin 4 → ℝ) = fun t => jet F k (β, W t) :=
    funext (iteratedDeriv_eq_jet F hF β (W : ℝ → Fin 4 → ℝ) hlimitODE k)
  simpa only [heqn, heq] using hJU

end GiantVortex.SmoothODEJets

end
