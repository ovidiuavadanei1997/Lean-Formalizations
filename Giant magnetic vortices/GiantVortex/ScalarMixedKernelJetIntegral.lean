module

public import GiantVortex.ScalarMixedKernelIntegral

/-! Piecewise integration of the first Green jet, including its source-variable jump. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedKernelIntegral

/-- The first-x-derivative trace kernel, with the left trace at the diagonal. -/
@[expose] noncomputable def jetKernel (d dp ell ellp : ℝ → ℝ) (x s : ℝ) : ℝ :=
  if x ≤ s then -ellp x * d s else -dp x * ell s

/-- The first-jet kernel is integrable against continuous forcing, even across the diagonal. -/
theorem intervalIntegrable_jetKernel_mul {K T x : ℝ} {d dp ell ellp F : ℝ → ℝ}
    (hd : ContinuousOn d (Icc K T)) (hell : ContinuousOn ell (Icc K T))
    (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    IntervalIntegrable (fun s => jetKernel d dp ell ellp x s * F s) volume K T := by
  have hl := (((hell.const_mul (-dp x)).mul hF).mono
    (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have hl' : IntervalIntegrable (fun s => jetKernel d dp ell ellp x s * F s) volume K x :=
    hl.congr_uIoo (fun s hs => congrArg (fun z : ℝ => z * F s)
      (ite_eq_right (not_le.mpr (((uIoo_of_le hx.1) ▸ hs).2))).symm)
  have hr := (((hd.const_mul (-ellp x)).mul hF).mono
    (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hx.2
  have hr' : IntervalIntegrable (fun s => jetKernel d dp ell ellp x s * F s) volume x T :=
    hr.congr_uIoo (fun s hs => congrArg (fun z : ℝ => z * F s)
      (ite_eq_left (((uIoo_of_le hx.2) ▸ hs).1.le)).symm)
  exact hl'.trans hr'

/-- The first-jet integral on the left branch has the expected separated form. -/
theorem integral_jetKernel_left (d dp ell ellp F : ℝ → ℝ) {K x : ℝ} (hKx : K ≤ x) :
    (∫ s in K..x, jetKernel d dp ell ellp x s * F s) =
      -dp x * (∫ s in K..x, ell s * F s) :=
  (intervalIntegral.integral_congr_Ioo_of_le hKx (fun s hs =>
    (congrArg (fun z : ℝ => z * F s) (ite_eq_right (not_le.mpr hs.2))).trans
      (mul_assoc (-dp x) (ell s) (F s)))).trans
        (intervalIntegral.integral_const_mul (-dp x) (fun s => ell s * F s))

/-- The first-jet integral on the right branch has the expected separated form. -/
theorem integral_jetKernel_right (d dp ell ellp F : ℝ → ℝ) {x T : ℝ} (hxT : x ≤ T) :
    (∫ s in x..T, jetKernel d dp ell ellp x s * F s) =
      -ellp x * (∫ s in x..T, d s * F s) :=
  (intervalIntegral.integral_congr_Ioo_of_le hxT (fun s hs =>
    (congrArg (fun z : ℝ => z * F s) (ite_eq_left hs.1.le)).trans
      (mul_assoc (-ellp x) (d s) (F s)))).trans
        (intervalIntegral.integral_const_mul (-ellp x) (fun s => d s * F s))

/-- Integrating the discontinuous trace kernel gives the classical split first jet. -/
theorem integral_jetKernel_eq_responseJet {K T x : ℝ} {d dp ell ellp F : ℝ → ℝ}
    (hd : ContinuousOn d (Icc K T)) (hell : ContinuousOn ell (Icc K T))
    (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    (∫ s in K..T, jetKernel d dp ell ellp x s * F s) =
      ScalarMixedGreenCalculus.responseJet d dp ell ellp F K T x := by
  have hi := intervalIntegrable_jetKernel_mul (dp := dp) (ellp := ellp) hd hell hF hx
  have hs := (IntervalIntegrable.trans_iff ((uIcc_of_le (hx.1.trans hx.2)).symm ▸ hx)).mp hi
  rw [← intervalIntegral.integral_add_adjacent_intervals hs.1 hs.2,
    integral_jetKernel_left d dp ell ellp F hx.1, integral_jetKernel_right d dp ell ellp F hx.2,
    ScalarMixedGreenCalculus.responseJet]
  ring

end GiantVortex.ScalarMixedKernelIntegral
end
