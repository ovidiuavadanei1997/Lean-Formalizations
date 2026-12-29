module

public import GiantVortex.ScalarMixedGreenCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Mixed uniqueness from interior equations and continuous endpoint traces. -/

public section
open Set
namespace GiantVortex.ScalarMixedInteriorUniqueness

theorem eq_of_hasDerivAt_zero {K T : ℝ} (hKT : K < T) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc K T)) (hd : ∀ x ∈ Ioo K T, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Icc K T) (hy : y ∈ Icc K T) : f x = f y := by
  obtain ⟨a, ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo K T).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv)
  have hclosed : ∀ z ∈ Icc K T, f z = a := fun z hz =>
    ((hc z hz).mono Ioo_subset_Icc_self).eq_const_of_mem_closure
      ((closure_Ioo hKT.ne).symm ▸ hz) ha
  exact (hclosed x hx).trans (hclosed y hy).symm

/-- Interior homogeneous equations suffice for mixed uniqueness up to both endpoints. -/
theorem homogeneous_mixed_zero {K T : ℝ} (hKT : K < T) {V d dp u up : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (huc : ContinuousOn u (Icc K T)) (hupc : ContinuousOn up (Icc K T))
    (hd : ∀ y ∈ Ioo K T, HasDerivAt d (dp y) y)
    (hdp : ∀ y ∈ Ioo K T, HasDerivAt dp (V y * d y) y)
    (hu : ∀ y ∈ Ioo K T, HasDerivAt u (up y) y)
    (hup : ∀ y ∈ Ioo K T, HasDerivAt up (V y * u y) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (huK : u K = 0)
    (hWT : u T * dp T - up T * d T = 0) :
    ∀ x ∈ Icc K T, u x = 0 ∧ up x = 0 := by
  have hWd : ∀ x ∈ Ioo K T, HasDerivAt (fun t => u t * dp t - up t * d t) 0 x :=
    fun x hx => (((hu x hx).mul (hdp x hx)).sub ((hup x hx).mul (hd x hx))).congr_deriv (by ring)
  have hWzero : ∀ x ∈ Icc K T, u x * dp x - up x * d x = 0 := fun x hx =>
    (eq_of_hasDerivAt_zero hKT ((huc.mul hdpc).sub (hupc.mul hdc)) hWd hx ⟨hKT.le, le_rfl⟩).trans hWT
  have hnum : ∀ x ∈ Icc K T, up x * d x - u x * dp x = 0 :=
    fun x hx => sub_eq_zero.mpr (sub_eq_zero.mp (hWzero x hx)).symm
  have hqd : ∀ x ∈ Ioo K T, HasDerivAt (fun t => u t / d t) 0 x :=
    fun x hx => ((hu x hx).div (hd x hx) (hne x (Ioo_subset_Icc_self hx))).congr_deriv
      (by rw [hnum x (Ioo_subset_Icc_self hx), zero_div])
  have hqzero : ∀ x ∈ Icc K T, u x / d x = 0 := fun x hx => by
    simpa only [Pi.div_apply, huK, zero_div] using
      (eq_of_hasDerivAt_zero hKT (huc.div hdc hne) hqd hx ⟨le_rfl, hKT.le⟩)
  have hzero : ∀ x ∈ Icc K T, u x = 0 :=
    fun x hx => (div_eq_zero_iff.mp (hqzero x hx)).resolve_right (hne x hx)
  exact fun x hx => ⟨hzero x hx,
    (mul_eq_zero.mp (show up x * d x = 0 by simpa only [hzero x hx, zero_mul, sub_zero] using hnum x hx)).resolve_right (hne x hx)⟩

/-- Equal mixed data determine both coordinates without any endpoint second derivative. -/
theorem mixed_solution_unique {K T : ℝ} (hKT : K < T) {V d dp F u up v vp : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (huc : ContinuousOn u (Icc K T)) (hupc : ContinuousOn up (Icc K T))
    (hvc : ContinuousOn v (Icc K T)) (hvpc : ContinuousOn vp (Icc K T))
    (hd : ∀ y ∈ Ioo K T, HasDerivAt d (dp y) y)
    (hdp : ∀ y ∈ Ioo K T, HasDerivAt dp (V y * d y) y)
    (hu : ∀ y ∈ Ioo K T, HasDerivAt u (up y) y)
    (hup : ∀ y ∈ Ioo K T, HasDerivAt up (V y * u y + F y) y)
    (hv : ∀ y ∈ Ioo K T, HasDerivAt v (vp y) y)
    (hvp : ∀ y ∈ Ioo K T, HasDerivAt vp (V y * v y + F y) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (hK : u K = v K)
    (hT : u T * dp T - up T * d T = v T * dp T - vp T * d T) :
    ∀ x ∈ Icc K T, u x = v x ∧ up x = vp x :=
  fun x hx => (homogeneous_mixed_zero (u := fun t => u t - v t) (up := fun t => up t - vp t) hKT hdc hdpc (huc.sub hvc) (hupc.sub hvpc) hd hdp
    (fun y hy => (hu y hy).sub (hv y hy))
    (fun y hy => ((hup y hy).sub (hvp y hy)).congr_deriv (by ring))
    hne (sub_eq_zero.mpr hK) (by linear_combination hT) x hx).imp sub_eq_zero.mp sub_eq_zero.mp

end GiantVortex.ScalarMixedInteriorUniqueness
end
