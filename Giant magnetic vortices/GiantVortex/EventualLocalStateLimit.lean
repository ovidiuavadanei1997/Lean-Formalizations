module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-! Passing actual differential equations to limits on expanding domains.
The equations are needed eventually on each compact interval, so continuous
extensions outside the physical radial domain impose no extra ODE premise. -/

public section
open Set Filter Topology
open scoped Topology
namespace GiantVortex.LocalStateLimit

theorem locallyUniformly_of_tendstoUniformlyOn_Icc
    {E : Type*} [UniformSpace E] {F : ℕ → ℝ → E} {g : ℝ → E}
    (h : ∀ T : ℝ, TendstoUniformlyOn F g atTop (Icc (-T) T)) :
    TendstoLocallyUniformly F g atTop := by
  intro V hV x
  refine ⟨Icc (-(|x| + 1)) (|x| + 1), ?_, h (|x| + 1) V hV⟩
  exact Icc_mem_nhds (by linarith only [neg_abs_le x])
    (by linarith only [le_abs_self x])

/-- Continuous fields pass to limits even when the actual equations are
available only eventually on each fixed interval. -/
theorem hasDerivAt_of_eventual_local_field_limit
    (F : (ℝ × ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hF : Continuous F)
    (Pn : ℕ → C(ℝ, ℝ × ℝ)) (P : C(ℝ, ℝ × ℝ))
    (Wn : ℕ → C(ℝ, Fin 4 → ℝ)) (W : C(ℝ, Fin 4 → ℝ))
    (hP : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => (Pn n : ℝ → ℝ × ℝ)) (P : ℝ → ℝ × ℝ) atTop (Icc (-T) T))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun n => (Wn n : ℝ → Fin 4 → ℝ)) (W : ℝ → Fin 4 → ℝ)
      atTop (Icc (-T) T))
    (hode : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Ioo (-T) T,
      HasDerivAt (Wn n : ℝ → Fin 4 → ℝ) (F (Pn n x, Wn n x)) x) :
    ∀ x : ℝ, HasDerivAt (W : ℝ → Fin 4 → ℝ) (F (P x, W x)) x := by
  have hPloc := locallyUniformly_of_tendstoUniformlyOn_Icc hP
  have hWloc := locallyUniformly_of_tendstoUniformlyOn_Icc hW
  let Qn : ℕ → C(ℝ, (ℝ × ℝ) × (Fin 4 → ℝ)) := fun n =>
    ⟨fun x => (Pn n x, Wn n x), (Pn n).continuous.prodMk (Wn n).continuous⟩
  let Q : C(ℝ, (ℝ × ℝ) × (Fin 4 → ℝ)) :=
    ⟨fun x => (P x, W x), P.continuous.prodMk W.continuous⟩
  have hQ : Tendsto Qn atTop (𝓝 Q) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly (hPloc.prodMk hWloc)
  let Fc : C((ℝ × ℝ) × (Fin 4 → ℝ), Fin 4 → ℝ) := ⟨F, hF⟩
  have hD : Tendsto (fun n => Fc.comp (Qn n)) atTop (𝓝 (Fc.comp Q)) :=
    ((ContinuousMap.continuous_postcomp Fc).tendsto Q).comp hQ
  have hDloc : TendstoLocallyUniformly
      (fun n x => F (Pn n x, Wn n x)) (fun x => F (P x, W x)) atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hD
  have hWpoint (x : ℝ) : Tendsto (fun n => Wn n x) atTop (𝓝 (W x)) :=
    (hW (|x|)).tendsto_at ⟨neg_abs_le x, le_abs_self x⟩
  intro x
  exact hasDerivAt_of_tendstoLocallyUniformlyOn (s := Ioo (-(|x| + 1)) (|x| + 1))
    isOpen_Ioo hDloc.tendstoLocallyUniformlyOn (hode (|x| + 1))
    (fun y _hy => hWpoint y)
    ⟨by linarith only [neg_abs_le x], by linarith only [le_abs_self x]⟩

end GiantVortex.LocalStateLimit
end
