module

public import GiantVortex.LinearIVPParameterContinuity
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Parameter continuity at arbitrary times, obtained from the general Gronwall
estimate by an affine change of the time variable on the fixed interval [0,1]. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.LinearIVP

/-- Global solutions of a jointly continuous linear ODE, all initialized at the
same real time and vector, depend continuously on the parameter at every real
time. The affine time change includes backward evolution and equal times. -/
theorem continuous_linear_paths_of_same_initial
    {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : P → ℝ → E →L[ℝ] E} {f : P → ℝ → E}
    {s : ℝ} {z₀ : E}
    (hA : Continuous A.uncurry)
    (hdf : ∀ p t, HasDerivAt (f p) (A p t (f p t)) t)
    (hinit : ∀ p, f p s = z₀) (t : ℝ) :
    Continuous (fun p => f p t) := by
  let g : P → ℝ → E := fun p u => f p (s + (t - s) * u)
  let B : P → ℝ → E →L[ℝ] E := fun p u => (t - s) • A p (s + (t - s) * u)
  have hB : Continuous B.uncurry :=
    (hA.comp (continuous_fst.prodMk
      (show Continuous (fun z : P × ℝ => s + (t - s) * z.2) from
        continuous_const.add (continuous_const.mul continuous_snd)))).const_smul (t - s)
  have hg (p : P) (u : ℝ) : HasDerivAt (g p) (B p u (g p u)) u := by
    simpa only [g, B, Function.comp_def, id_eq, mul_one, smul_apply] using
      (hdf p (s + (t - s) * u)).scomp u
        (((hasDerivAt_id u).const_mul (t - s)).const_add s)
  have hlim (p₀ : P) : TendstoUniformlyOn g (g p₀) (𝓝 p₀) (Icc (0 : ℝ) 1) :=
    tendstoUniformlyOn_linear_paths_of_same_initial hB.continuousOn
      (fun p => (continuous_iff_continuousAt.mpr (fun u => (hg p u).continuousAt)).continuousOn)
      (fun p u _ => (hg p u).hasDerivWithinAt)
      (fun p => by simpa only [g, mul_zero, add_zero] using hinit p) p₀
  exact continuous_iff_continuousAt.mpr (fun p₀ => by
    simpa only [ContinuousAt, g, mul_one, ← add_sub_assoc, add_sub_cancel_left] using
      (hlim p₀).tendsto_at (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩))

end GiantVortex.LinearIVP

end
