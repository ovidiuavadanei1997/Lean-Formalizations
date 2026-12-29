module

public import GiantVortex.InterfaceParameterLimit
public import GiantVortex.SmoothODEJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import GiantVortex.InterfaceSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open Set Filter Topology
open scoped Topology ContDiff

namespace GiantVortex.InterfaceJetContinuity

private def field (z : ℝ × (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  ![z.2 1, (z.2 2) ^ 2 * z.2 0 + z.1 * z.2 0 * ((z.2 0) ^ 2 - 1),
    z.2 3, 2 * z.2 2 * (z.2 0) ^ 2]

private theorem smooth_field : ContDiff ℝ ∞ field := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : ℝ × (Fin 4 → ℝ) => z.2 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × (Fin 4 → ℝ) =>
      (z.2 2) ^ 2 * z.2 0 + z.1 * z.2 0 * ((z.2 0) ^ 2 - 1))
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × (Fin 4 → ℝ) => z.2 3)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × (Fin 4 → ℝ) => 2 * z.2 2 * (z.2 0) ^ 2)
    fun_prop

private theorem smooth_state {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (CHMOIVP.state Φ Γ) := by
  have hΦd := (contDiff_infty_iff_deriv.mp hΦ).2
  have hΓd := (contDiff_infty_iff_deriv.mp hΓ).2
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ Φ
    exact hΦ
  · change ContDiff ℝ ∞ (deriv Φ)
    exact hΦd
  · change ContDiff ℝ ∞ Γ
    exact hΓ
  · change ContDiff ℝ ∞ (deriv Γ)
    exact hΓd

private theorem state_ode {β : Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceSolution β U) (y : ℝ) :
    HasDerivAt (CHMOIVP.state U.1 U.2)
      (field ((β : ℝ), CHMOIVP.state U.1 U.2 y)) y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt U.1 (deriv U.1 y) y
    exact (hU.1.differentiable (by norm_num) y).hasDerivAt
  · change HasDerivAt (deriv U.1)
      (U.2 y ^ 2 * U.1 y + (β : ℝ) * U.1 y * (U.1 y ^ 2 - 1)) y
    rw [← hU.2.2.1 y]
    exact (hU.1.differentiable_deriv_two y).hasDerivAt
  · change HasDerivAt U.2 (deriv U.2 y) y
    exact (hU.2.1.differentiable (by norm_num) y).hasDerivAt
  · change HasDerivAt (deriv U.2) (2 * U.2 y * U.1 y ^ 2) y
    rw [← hU.2.2.2.1 y]
    exact (hU.2.1.differentiable_deriv_two y).hasDerivAt

private theorem smooth_iteratedDeriv {W : ℝ → Fin 4 → ℝ}
    (hW : ContDiff ℝ ∞ W) (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k W) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv k hW

private theorem iteratedDeriv_coordinate {W : ℝ → Fin 4 → ℝ}
    (hW : ContDiff ℝ ∞ W) (k : ℕ) (i : Fin 4) :
    iteratedDeriv k (fun y => W y i) = fun y => iteratedDeriv k W y i := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    funext y
    exact (hasDerivAt_pi.mp
      (((smooth_iteratedDeriv hW k).differentiable (by simp) y).hasDerivAt) i).deriv

private noncomputable def tailJetMap (k : ℕ)
    (q : (ℝ × (Fin 4 → ℝ)) × ℝ) : Fin 4 → ℝ :=
  ![q.1.2 0,
    q.1.2 2 + Real.sqrt q.1.1 * iteratedDeriv k (fun t : ℝ => t) q.2,
    iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) q.2 - q.1.2 0, q.1.2 2]

private theorem continuous_tailJetMap (k : ℕ) : Continuous (tailJetMap k) := by
  have hId : Continuous (iteratedDeriv k (fun t : ℝ => t)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv k (contDiff_id : ContDiff ℝ ∞ (fun t : ℝ => t))).continuous
  have hOne : Continuous (iteratedDeriv k (fun _ : ℝ => (1 : ℝ))) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv k (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)))).continuous
  have h0 : Continuous (fun q : (ℝ × (Fin 4 → ℝ)) × ℝ => q.1.2 0) :=
    (continuous_apply 0).comp (continuous_snd.comp continuous_fst)
  have h2 : Continuous (fun q : (ℝ × (Fin 4 → ℝ)) × ℝ => q.1.2 2) :=
    (continuous_apply 2).comp (continuous_snd.comp continuous_fst)
  have hroot : Continuous (fun q : (ℝ × (Fin 4 → ℝ)) × ℝ => Real.sqrt q.1.1) :=
    Real.continuous_sqrt.comp (continuous_fst.comp continuous_fst)
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : (ℝ × (Fin 4 → ℝ)) × ℝ => q.1.2 0)
    exact h0
  · change Continuous (fun q : (ℝ × (Fin 4 → ℝ)) × ℝ =>
      q.1.2 2 + Real.sqrt q.1.1 * iteratedDeriv k (fun t : ℝ => t) q.2)
    exact h2.add (hroot.mul (hId.comp continuous_snd))
  · change Continuous (fun q : (ℝ × (Fin 4 → ℝ)) × ℝ =>
      iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) q.2 - q.1.2 0)
    exact (hOne.comp continuous_snd).sub h0
  · change Continuous (fun q : (ℝ × (Fin 4 → ℝ)) × ℝ => q.1.2 2)
    exact h2

private theorem tail_jet_formula {Φ Γ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΓ : ContDiff ℝ ∞ Γ) (β : ℝ) (k : ℕ) (y : ℝ) :
    ![iteratedDeriv k Φ y,
      iteratedDeriv k (fun t => Γ t + Real.sqrt β * t) y,
      iteratedDeriv k (fun t => 1 - Φ t) y, iteratedDeriv k Γ y] =
    tailJetMap k ((β, iteratedDeriv k (CHMOIVP.state Φ Γ) y), y) := by
  have hstate := smooth_state hΦ hΓ
  have h0 := congrFun (iteratedDeriv_coordinate hstate k 0) y
  have h2 := congrFun (iteratedDeriv_coordinate hstate k 2) y
  change iteratedDeriv k Φ y = iteratedDeriv k (CHMOIVP.state Φ Γ) y 0 at h0
  change iteratedDeriv k Γ y = iteratedDeriv k (CHMOIVP.state Φ Γ) y 2 at h2
  have hΦk := (contDiff_infty.mp hΦ k).contDiffAt (x := y)
  have hΓk := (contDiff_infty.mp hΓ k).contDiffAt (x := y)
  have hlink : ContDiffAt ℝ k (fun t : ℝ => Real.sqrt β * t) y :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ k (fun t : ℝ => Real.sqrt β * t)).contDiffAt
  ext i
  fin_cases i
  · change iteratedDeriv k Φ y = iteratedDeriv k (CHMOIVP.state Φ Γ) y 0
    exact h0
  · change iteratedDeriv k (fun t => Γ t + Real.sqrt β * t) y =
      iteratedDeriv k (CHMOIVP.state Φ Γ) y 2 +
        Real.sqrt β * iteratedDeriv k (fun t : ℝ => t) y
    rw [iteratedDeriv_fun_add hΓk hlink, iteratedDeriv_const_mul_field, h2]
  · change iteratedDeriv k (fun t => 1 - Φ t) y =
      iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) y - iteratedDeriv k (CHMOIVP.state Φ Γ) y 0
    rw [iteratedDeriv_fun_sub contDiffAt_const hΦk, h0]
  · change iteratedDeriv k Γ y = iteratedDeriv k (CHMOIVP.state Φ Γ) y 2
    exact h2

private theorem locallyUniformly_of_Icc
    {F : ℕ → ℝ → Fin 4 → ℝ} {g : ℝ → Fin 4 → ℝ}
    (h : ∀ T : ℝ, TendstoUniformlyOn F g atTop (Icc (-T) T)) :
    TendstoLocallyUniformly F g atTop := by
  intro V hV x
  refine ⟨Icc (-(|x| + 1)) (|x| + 1), ?_, h (|x| + 1) V hV⟩
  exact Icc_mem_nhds (by linarith only [neg_abs_le x])
    (by linarith only [le_abs_self x])

/-- All four actual profile jets converge on every compact interval, with
the source coefficient's own affine baseline at each sequence member. All
state convergence, smoothness and differentiated equations are produced. -/
theorem tail_jets_tendstoUniformlyOn {b a : ℝ}
    (hb : 0 < b) (ha : 2 ≤ a) (hba : 16 ≤ b * a ^ 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) (β : Ioo (0 : ℝ) 4)
    (Us : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hbβ : ∀ n, b ≤ (βs n : ℝ))
    (hU : ∀ n, InterfaceSolution (βs n) (Us n))
    (hβ : Tendsto (fun n => (βs n : ℝ)) atTop (𝓝 (β : ℝ))) :
    ∀ k : ℕ, ∀ T : ℝ, TendstoUniformlyOn
      (fun n y => ![iteratedDeriv k (Us n).1 y,
        iteratedDeriv k (fun t => (Us n).2 t + Real.sqrt (βs n : ℝ) * t) y,
        iteratedDeriv k (fun t => 1 - (Us n).1 t) y, iteratedDeriv k (Us n).2 y])
      (fun y => ![iteratedDeriv k (interfaceOrbit β).1 y,
        iteratedDeriv k (fun t => (interfaceOrbit β).2 t + Real.sqrt (β : ℝ) * t) y,
        iteratedDeriv k (fun t => 1 - (interfaceOrbit β).1 t) y,
        iteratedDeriv k (interfaceOrbit β).2 y]) atTop (Icc (-T) T) := by
  have hsmooth (n : ℕ) := InterfaceSmoothness.contDiff_infty_profiles (βs n : ℝ)
    (Us n).1 (Us n).2 (hU n).1 (hU n).2.1
    (fun y => ⟨(hU n).2.2.1 y, (hU n).2.2.2.1 y⟩)
  have hcanonical : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hcanonicalSmooth := InterfaceSmoothness.contDiff_infty_profiles (β : ℝ)
    (interfaceOrbit β).1 (interfaceOrbit β).2 hcanonical.1 hcanonical.2.1
    (fun y => ⟨hcanonical.2.2.1 y, hcanonical.2.2.2.1 y⟩)
  let Wn : ℕ → C(ℝ, Fin 4 → ℝ) := fun n =>
    ⟨CHMOIVP.state (Us n).1 (Us n).2, (smooth_state (hsmooth n).1 (hsmooth n).2).continuous⟩
  let W : C(ℝ, Fin 4 → ℝ) :=
    ⟨CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2,
      (smooth_state hcanonicalSmooth.1 hcanonicalSmooth.2).continuous⟩
  have hstate := InterfaceParameterLimit.tendstoUniformlyOn_states_of_tendsto_parameters
    hb ha hba βs β Us hbβ hU hβ
  have hD := SmoothODEJets.tendstoUniformlyOn_iteratedDeriv_of_state_limit
    field smooth_field (fun n => (βs n : ℝ)) (β : ℝ) Wn W hβ hstate
    (fun n y => state_ode (hU n) y)
  intro k T
  have hDnCont (n : ℕ) : Continuous (iteratedDeriv k (Wn n : ℝ → Fin 4 → ℝ)) :=
    (smooth_iteratedDeriv (smooth_state (hsmooth n).1 (hsmooth n).2) k).continuous
  have hDCont : Continuous (iteratedDeriv k (W : ℝ → Fin 4 → ℝ)) :=
    (smooth_iteratedDeriv (smooth_state hcanonicalSmooth.1 hcanonicalSmooth.2) k).continuous
  have hDloc := locallyUniformly_of_Icc (hD k)
  have hβloc : TendstoLocallyUniformly (fun n (_ : ℝ) => (βs n : ℝ))
      (fun _ : ℝ => (β : ℝ)) atTop :=
    hβ.tendstoUniformly_const.tendstoLocallyUniformly
  let Id : C(ℝ, ℝ) := ⟨fun y => y, continuous_id⟩
  have hId : Tendsto (fun _ : ℕ => Id) atTop (𝓝 Id) := tendsto_const_nhds
  have hIdloc : TendstoLocallyUniformly (fun _ : ℕ => (fun y : ℝ => y))
      (fun y : ℝ => y) atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hId
  let Pn : ℕ → C(ℝ, (ℝ × (Fin 4 → ℝ)) × ℝ) := fun n =>
    ⟨fun y => (((βs n : ℝ), iteratedDeriv k (Wn n : ℝ → Fin 4 → ℝ) y), y),
      (continuous_const.prodMk (hDnCont n)).prodMk continuous_id⟩
  let P : C(ℝ, (ℝ × (Fin 4 → ℝ)) × ℝ) :=
    ⟨fun y => (((β : ℝ), iteratedDeriv k (W : ℝ → Fin 4 → ℝ) y), y),
      (continuous_const.prodMk hDCont).prodMk continuous_id⟩
  have hP : Tendsto Pn atTop (𝓝 P) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly ((hβloc.prodMk hDloc).prodMk hIdloc)
  let H : C((ℝ × (Fin 4 → ℝ)) × ℝ, Fin 4 → ℝ) :=
    ⟨tailJetMap k, continuous_tailJetMap k⟩
  have hH : Tendsto (fun n => H.comp (Pn n)) atTop (𝓝 (H.comp P)) :=
    ((ContinuousMap.continuous_postcomp H).tendsto P).comp hP
  have hHU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hH
    (Icc (-T) T) (ConditionallyCompleteLinearOrder.isCompact_Icc _ _)
  change TendstoUniformlyOn
    (fun n y => tailJetMap k (((βs n : ℝ), iteratedDeriv k (Wn n : ℝ → Fin 4 → ℝ) y), y))
    (fun y => tailJetMap k (((β : ℝ), iteratedDeriv k (W : ℝ → Fin 4 → ℝ) y), y))
    atTop (Icc (-T) T) at hHU
  have hmapN (n : ℕ) (y : ℝ) :
      tailJetMap k (((βs n : ℝ), iteratedDeriv k (Wn n : ℝ → Fin 4 → ℝ) y), y) =
      ![iteratedDeriv k (Us n).1 y,
        iteratedDeriv k (fun t => (Us n).2 t + Real.sqrt (βs n : ℝ) * t) y,
        iteratedDeriv k (fun t => 1 - (Us n).1 t) y, iteratedDeriv k (Us n).2 y] :=
    (tail_jet_formula (hsmooth n).1 (hsmooth n).2 (βs n : ℝ) k y).symm
  have hmap (y : ℝ) :
      tailJetMap k (((β : ℝ), iteratedDeriv k (W : ℝ → Fin 4 → ℝ) y), y) =
      ![iteratedDeriv k (interfaceOrbit β).1 y,
        iteratedDeriv k (fun t => (interfaceOrbit β).2 t + Real.sqrt (β : ℝ) * t) y,
        iteratedDeriv k (fun t => 1 - (interfaceOrbit β).1 t) y,
        iteratedDeriv k (interfaceOrbit β).2 y] :=
    (tail_jet_formula hcanonicalSmooth.1 hcanonicalSmooth.2 (β : ℝ) k y).symm
  simpa only [hmapN, hmap] using hHU

end GiantVortex.InterfaceJetContinuity

end
