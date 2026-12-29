module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Actual interface state equations pass to compact-interval uniform limits

The generic theorem passes an actual parameter-dependent continuous field to
the limit, using genuine continuous postcomposition in the compact-open
topology. Thus its derivative convergence is proved rather than assumed.
The physical wrapper proves continuity of the literal four-coordinate
interface polynomial and has no field-regularity premise.

There is no compactness, tail, classification or endpoint assumption here.
The supplied curves and their actual differential equations are the data.
-/

public section

open Set Filter Topology
open scoped Topology

namespace GiantVortex.InterfaceStateLimit

private theorem locallyUniformly_of_Icc
    {F : ℕ → ℝ → Fin 4 → ℝ} {g : ℝ → Fin 4 → ℝ}
    (h : ∀ T : ℝ, TendstoUniformlyOn F g atTop (Icc (-T) T)) :
    TendstoLocallyUniformly F g atTop := by
  intro V hV x
  refine ⟨Icc (-(|x| + 1)) (|x| + 1), ?_, h (|x| + 1) V hV⟩
  exact Icc_mem_nhds (by linarith only [neg_abs_le x])
    (by linarith only [le_abs_self x])

/-- A supplied actual continuous parameter-dependent field passes to the
limit of global state curves. Derivative convergence is a consequence of
continuous compact-open postcomposition, not an additional hypothesis. -/
theorem hasDerivAt_of_continuous_field_limit
    (F : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hF : Continuous F)
    (βs : ℕ → ℝ) (β : ℝ)
    (Wn : ℕ → C(ℝ, Fin 4 → ℝ)) (W : C(ℝ, Fin 4 → ℝ))
    (hβ : Tendsto βs atTop (𝓝 β))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => (Wn n : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ)
      atTop (Icc (-T) T))
    (hode : ∀ n : ℕ, ∀ x : ℝ,
      HasDerivAt (Wn n : ℝ → Fin 4 → ℝ) (F (βs n, Wn n x)) x) :
    ∀ x : ℝ, HasDerivAt (W : ℝ → Fin 4 → ℝ) (F (β, W x)) x := by
  have hWloc : TendstoLocallyUniformly
      (fun n => (Wn n : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ) atTop :=
    locallyUniformly_of_Icc hW
  have hβloc : TendstoLocallyUniformly (fun n (_ : ℝ) => βs n)
      (fun _ : ℝ => β) atTop :=
    hβ.tendstoUniformly_const.tendstoLocallyUniformly
  let Pn : ℕ → C(ℝ, ℝ × (Fin 4 → ℝ)) := fun n =>
    ⟨fun x => (βs n, Wn n x), continuous_const.prodMk (Wn n).continuous⟩
  let P : C(ℝ, ℝ × (Fin 4 → ℝ)) :=
    ⟨fun x => (β, W x), continuous_const.prodMk W.continuous⟩
  have hP : Tendsto Pn atTop (𝓝 P) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly (hβloc.prodMk hWloc)
  let Fc : C(ℝ × (Fin 4 → ℝ), Fin 4 → ℝ) := ⟨F, hF⟩
  have hD : Tendsto (fun n => Fc.comp (Pn n)) atTop (𝓝 (Fc.comp P)) :=
    ((ContinuousMap.continuous_postcomp Fc).tendsto P).comp hP
  have hDloc : TendstoLocallyUniformly
      (fun n x => F (βs n, Wn n x)) (fun x => F (β, W x)) atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hD
  have hWpoint (x : ℝ) : Tendsto (fun n => Wn n x) atTop (𝓝 (W x)) :=
    (hW (|x|)).tendsto_at ⟨neg_abs_le x, le_abs_self x⟩
  intro x
  exact hasDerivAt_of_tendstoLocallyUniformlyOn (s := univ) isOpen_univ
    hDloc.tendstoLocallyUniformlyOn
    (Eventually.of_forall (fun n y _hy => hode n y))
    (fun y _hy => hWpoint y) (mem_univ x)

/-- Compact-interval uniform limits of actual literal interface state
curves satisfy the same literal state equations with the limiting real
coefficient. The sequence coefficient is exactly `βs n`. -/
theorem hasDerivAt_interface_of_tendstoUniformlyOn_Icc
    (βs : ℕ → ℝ) (β : ℝ)
    (Wn : ℕ → C(ℝ, Fin 4 → ℝ)) (W : C(ℝ, Fin 4 → ℝ))
    (hβ : Tendsto βs atTop (𝓝 β))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => (Wn n : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ)
      atTop (Icc (-T) T))
    (hode : ∀ n : ℕ, ∀ x : ℝ,
      HasDerivAt (Wn n : ℝ → Fin 4 → ℝ)
        ![Wn n x 1,
          (Wn n x 2) ^ 2 * Wn n x 0 + βs n * Wn n x 0 * ((Wn n x 0) ^ 2 - 1),
          Wn n x 3, 2 * Wn n x 2 * (Wn n x 0) ^ 2] x) :
    ∀ x : ℝ, HasDerivAt (W : ℝ → Fin 4 → ℝ)
      ![W x 1, (W x 2) ^ 2 * W x 0 + β * W x 0 * ((W x 0) ^ 2 - 1),
        W x 3, 2 * W x 2 * (W x 0) ^ 2] x := by
  let F : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun z =>
    ![z.2 1, (z.2 2) ^ 2 * z.2 0 + z.1 * z.2 0 * ((z.2 0) ^ 2 - 1),
      z.2 3, 2 * z.2 2 * (z.2 0) ^ 2]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : ℝ × (Fin 4 → ℝ) => z.2 1)
      fun_prop
    · change Continuous (fun z : ℝ × (Fin 4 → ℝ) =>
        (z.2 2) ^ 2 * z.2 0 + z.1 * z.2 0 * ((z.2 0) ^ 2 - 1))
      fun_prop
    · change Continuous (fun z : ℝ × (Fin 4 → ℝ) => z.2 3)
      fun_prop
    · change Continuous (fun z : ℝ × (Fin 4 → ℝ) => 2 * z.2 2 * (z.2 0) ^ 2)
      fun_prop
  exact hasDerivAt_of_continuous_field_limit F hF βs β Wn W hβ hW hode

end GiantVortex.InterfaceStateLimit

end
