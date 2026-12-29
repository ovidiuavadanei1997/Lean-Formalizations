module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Continuity from residuals at the other actual solution; no parameter
continuity in operator norm is required. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem norm_sub_fixed_points_le_residual {E : Type*} [NormedAddCommGroup E]
    (P Q : E → E) (z u : E) (hP : P z = z) (hQ : Q u = u)
    (hlip : ‖P z-P u‖ ≤ (1/3:ℝ)*‖z-u‖) :
    ‖z-u‖ ≤ (3/2:ℝ)*‖P u-Q u‖ := by
  have he : z-u = (P z-P u)+(P u-Q u) := by rw [hP,hQ]; abel
  have hb := (congrArg norm he).trans_le (norm_add_le _ _)
  linarith only [hb,hlip]

theorem continuous_fixed_points_of_residual {A E : Type*}
    [TopologicalSpace A] [NormedAddCommGroup E]
    (P : A → E → E) (Z : A → E)
    (hfix : ∀ a, P a (Z a) = Z a)
    (hlip : ∀ a b, ‖P a (Z a)-P a (Z b)‖ ≤ (1/3:ℝ)*‖Z a-Z b‖)
    (hres : ∀ b, ContinuousAt (fun a => P a (Z b)) b) : Continuous Z := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun a => (3/2:ℝ)*‖P a (Z b)-P b (Z b)‖) (𝓝 b) (𝓝 0) := by
    have hc : ContinuousAt (fun a => (3/2:ℝ)*‖P a (Z b)-P b (Z b)‖) b :=
      ((hres b).sub continuousAt_const).norm.const_mul (3/2:ℝ)
    simpa only [ContinuousAt,sub_self,norm_zero,mul_zero] using hc
  exact squeeze_zero (fun _ => norm_nonneg _) (fun a =>
    norm_sub_fixed_points_le_residual (P a) (P b) (Z a) (Z b)
      (hfix a) (hfix b) (hlip a b)) hlim

theorem continuous_map_of_lipschitz_and_residual {A E F : Type*}
    [TopologicalSpace A] [NormedAddCommGroup E] [NormedAddCommGroup F]
    (P : A → E → F) (Z : A → E) (L : ℝ)
    (hZ : Continuous Z)
    (hlip : ∀ a b, ‖P a (Z a)-P a (Z b)‖ ≤ L*‖Z a-Z b‖)
    (hres : ∀ b, ContinuousAt (fun a => P a (Z b)) b) :
    Continuous (fun a => P a (Z a)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun a => L*‖Z a-Z b‖+‖P a (Z b)-P b (Z b)‖) (𝓝 b) (𝓝 0) := by
    have hc : ContinuousAt (fun a => L*‖Z a-Z b‖+‖P a (Z b)-P b (Z b)‖) b :=
      ((hZ.continuousAt.sub continuousAt_const).norm.const_mul L).add
        ((hres b).sub continuousAt_const).norm
    simpa only [ContinuousAt,sub_self,norm_zero,mul_zero,add_zero] using hc
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro a
  have he : P a (Z a)-P b (Z b) = (P a (Z a)-P a (Z b))+(P a (Z b)-P b (Z b)) := by abel
  exact (congrArg norm he).trans_le ((norm_add_le _ _).trans (add_le_add (hlip a b) le_rfl))

end GiantVortex.NonlinearLeft
end
