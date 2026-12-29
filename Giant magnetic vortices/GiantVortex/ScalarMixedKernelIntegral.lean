module

public import GiantVortex.ScalarMixedGreenCalculus
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Ring

/-! Integral algebra for the literal scalar mixed Green kernel. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedKernelIntegral

/-- The continuous scalar Green kernel, with its source variable last. -/
@[expose] noncomputable def kernel (d ell : ℝ → ℝ) (x s : ℝ) : ℝ :=
  if x ≤ s then -ell x * d s else -d x * ell s

/-- The literal unsplit integral of the piecewise kernel. -/
@[expose] noncomputable def integralResponse (d ell F : ℝ → ℝ) (K T x : ℝ) : ℝ :=
  ∫ s in K..T, kernel d ell x s * F s

theorem continuousOn_kernel {K T x : ℝ} {d ell : ℝ → ℝ}
    (hd : ContinuousOn d (Icc K T)) (hell : ContinuousOn ell (Icc K T)) :
    ContinuousOn (kernel d ell x) (Icc K T) := by
  apply ContinuousOn.if (p := fun s => x ≤ s) ?_
    ((hd.const_mul (-ell x)).mono inter_subset_left)
    ((hell.const_mul (-d x)).mono inter_subset_left)
  intro s hs
  have hsx : s = x := by
    simpa only [show {a : ℝ | x ≤ a} = Ici x from rfl, frontier_Ici, mem_singleton_iff] using hs.2
  subst s
  ring

theorem intervalIntegrable_kernel_mul {K T x : ℝ} {d ell F : ℝ → ℝ}
    (hKT : K ≤ T) (hd : ContinuousOn d (Icc K T))
    (hell : ContinuousOn ell (Icc K T)) (hF : ContinuousOn F (Icc K T)) :
    IntervalIntegrable (fun s => kernel d ell x s * F s) volume K T :=
  ((continuousOn_kernel hd hell).mul hF).intervalIntegrable_of_Icc hKT

theorem integral_kernel_left (d ell F : ℝ → ℝ) {K x : ℝ} (hKx : K ≤ x) :
    (∫ s in K..x, kernel d ell x s * F s) = -d x * (∫ s in K..x, ell s * F s) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hKx
  intro s hs
  simp only [kernel, not_le.mpr hs.2, ite_false, mul_assoc]

theorem integral_kernel_right (d ell F : ℝ → ℝ) {x T : ℝ} (hxT : x ≤ T) :
    (∫ s in x..T, kernel d ell x s * F s) = -ell x * (∫ s in x..T, d s * F s) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hxT
  intro s hs
  simp only [kernel, le_of_lt hs.1, ite_true, mul_assoc]

theorem integralResponse_eq_response {K T x : ℝ} {d ell F : ℝ → ℝ}
    (hd : ContinuousOn d (Icc K T)) (hell : ContinuousOn ell (Icc K T))
    (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    integralResponse d ell F K T x = ScalarMixedGreenCalculus.response d ell F K T x := by
  have hc := (continuousOn_kernel (x := x) hd hell).mul hF
  have hleft : IntervalIntegrable (fun s => kernel d ell x s * F s) volume K x :=
    (hc.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have hright : IntervalIntegrable (fun s => kernel d ell x s * F s) volume x T :=
    (hc.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
  rw [integralResponse, ← intervalIntegral.integral_add_adjacent_intervals hleft hright,
    integral_kernel_left d ell F hx.1, integral_kernel_right d ell F hx.2,
    ScalarMixedGreenCalculus.response]
  ring

/-- The full piecewise integral is exactly the split integral response. -/
theorem integral_piecewise_eq_split {K T x : ℝ} {d ell F : ℝ → ℝ}
    (hd : ContinuousOn d (Icc K T)) (hell : ContinuousOn ell (Icc K T))
    (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    (∫ s in K..T, (if x ≤ s then -ell x * d s else -d x * ell s) * F s) =
      -d x * (∫ s in K..x, ell s * F s) - ell x * (∫ s in x..T, d s * F s) :=
  integralResponse_eq_response hd hell hF hx

theorem integralResponse_left (d ell F : ℝ → ℝ) {K T : ℝ} (hKT : K ≤ T) :
    integralResponse d ell F K T K = -ell K * (∫ s in K..T, d s * F s) :=
  integral_kernel_right d ell F hKT

theorem integralResponse_right (d ell F : ℝ → ℝ) {K T : ℝ} (hKT : K ≤ T) :
    integralResponse d ell F K T T = -d T * (∫ s in K..T, ell s * F s) :=
  integral_kernel_left d ell F hKT

theorem integralResponse_left_zero {d ell F : ℝ → ℝ} {K T : ℝ} (hKT : K ≤ T)
    (hellK : ell K = 0) : integralResponse d ell F K T K = 0 := by
  simpa only [hellK, neg_zero, zero_mul] using integralResponse_left d ell F hKT

end GiantVortex.ScalarMixedKernelIntegral
end
