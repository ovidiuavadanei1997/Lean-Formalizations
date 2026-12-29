module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import GiantVortex.RadialCapBasic
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The manuscript's fixed smooth scalar cutoff and parabolic magnetic trial. -/

noncomputable section
@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialTrial

def scalar (R x : ℝ) : ℝ := Real.smoothTransition (x - R)

def magnetic (R x : ℝ) : ℝ := max (1 - x ^ 2 / R ^ 2) 0

theorem scalar_contDiff (R : ℝ) : ContDiff ℝ ∞ (scalar R) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem scalar_bounds (R x : ℝ) : 0 ≤ scalar R x ∧ scalar R x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem scalar_eq_zero {R x : ℝ} (hx : x ≤ R) : scalar R x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)

theorem scalar_eq_one {R x : ℝ} (hx : R + 1 ≤ x) : scalar R x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

theorem magnetic_continuous (R : ℝ) : Continuous (magnetic R) :=
  (continuous_const.sub ((continuous_id.pow 2).div_const (R ^ 2))).max continuous_const

theorem magnetic_ac (R A B : ℝ) : AbsolutelyContinuousOnInterval (magnetic R) A B := by
  change AbsolutelyContinuousOnInterval (fun x => max (1 - x ^ 2 / R ^ 2) 0) A B
  exact
    (LipschitzWith.max_const (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) 0).comp_absolutelyContinuousOnInterval
        ((contDiff_const.sub ((contDiff_id.pow 2).div_const (R ^ 2))).contDiffOn.absolutelyContinuousOnInterval)

theorem magnetic_eq_zero {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) : magnetic R x = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  nlinarith only [sq_nonneg (x - R), hR, hx]

theorem magnetic_eq_parabola {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ R) :
    magnetic R x = 1 - x ^ 2 / R ^ 2 := by
  apply max_eq_left
  apply sub_nonneg.mpr
  apply (div_le_one (sq_pos_of_pos hR)).mpr
  exact (sq_le_sq₀ hx hR.le).mpr hxR

theorem magnetic_bounds (R x : ℝ) : 0 ≤ magnetic R x ∧ magnetic R x ≤ 1 := by
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem coupling_zero {R x : ℝ} (hR : 0 < R) : magnetic R x * scalar R x = 0 := by
  by_cases hx : x ≤ R
  · rw [scalar_eq_zero hx, mul_zero]
  · rw [magnetic_eq_zero hR (le_of_not_ge hx), zero_mul]

theorem magnetic_hasDerivAt_inside {R x : ℝ} (hR : 0 < R) (hx : x ∈ Ioo 0 R) :
    HasDerivAt (magnetic R) (-2 * x / R ^ 2) x := by
  have heq : magnetic R =ᶠ[𝓝 x] (fun r => 1 - r ^ 2 / R ^ 2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with r hr
    exact magnetic_eq_parabola hR hr.1.le hr.2.le
  apply HasDerivAt.congr_of_eventuallyEq (h₁ := heq)
  convert (hasDerivAt_const x (1 : ℝ)).fun_sub
    (((hasDerivAt_id' x).pow 2).div_const (R ^ 2)) using 1
  ring

theorem magnetic_deriv_outside {R x : ℝ} (hR : 0 < R) (hx : R < x) :
    deriv (magnetic R) x = 0 := by
  have heq : magnetic R =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hx] with r hr
    exact magnetic_eq_zero hR hr.le
  simpa only [deriv_const] using heq.deriv_eq

end GiantVortex.RadialTrial
end
