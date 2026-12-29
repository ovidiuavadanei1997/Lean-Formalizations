module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! A finite endpoint limit from an integrable classical derivative. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialMagnetic

theorem exists_limit_at_zero_of_integrable_derivative {g f : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hf : ContinuousOn f (Ioi 0))
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (f x) x)
    (hI : IntervalIntegrable f volume 0 A) : ∃ c : ℝ, Tendsto g (𝓝[>] 0) (𝓝 c) := by
  let F : ℝ → ℝ := fun x => g A + ∫ t in A..x, f t
  have hFC : ContinuousOn F (uIcc 0 A) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hI right_mem_uIcc)
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hFC 0 left_mem_uIcc).mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hA) fun x hx => by
        rw [uIcc_of_le hA.le]
        exact ⟨hx.1.le, hx.2.le⟩))
  refine ⟨F 0, hlim.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hA] with x hx
  have hInt : IntervalIntegrable f volume x A :=
    (hf.mono fun _ ht => lt_of_lt_of_le hx.1 ht.1).intervalIntegrable_of_Icc hx.2.le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := A) (fun t ht => hd t (by
      have ht' : t ∈ Icc x A := (uIcc_of_le hx.2.le) ▸ ht
      exact lt_of_lt_of_le hx.1 ht'.1)) hInt
  dsimp only [F]
  rw [intervalIntegral.integral_symm]
  linarith only [he]

end GiantVortex.RadialMagnetic
end
