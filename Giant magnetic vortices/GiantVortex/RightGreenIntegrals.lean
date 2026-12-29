module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic upper-tail Green integrals and estimates from actual forcing
majorants. These conditional analytic facts do not construct Jacobi modes or
assert the interface right-stable theorem. -/

public section

open MeasureTheory Set

namespace GiantVortex.RightGreen

private theorem integrableOn_decay_exp {r : ℝ} (hr : 0 < r) (y : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-r * s)) (Ici y) := by
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_Ioi (a := -r) (by linarith) y)

private theorem integral_decay_exp {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (∫ s : ℝ in Ici y, Real.exp (-r * s)) = Real.exp (-r * y) / r := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -r < 0)]
  simp

private theorem sinh_exp_split {q : ℝ} (hq : 0 < q) (p y s : ℝ) :
    Real.sinh (q * (s - y)) / q * Real.exp (-p * s) =
      (Real.exp (-q * y) * Real.exp (-(p - q) * s) -
        Real.exp (q * y) * Real.exp (-(p + q) * s)) / (2 * q) := by
  have hm : Real.exp (q * (s - y)) * Real.exp (-p * s) =
      Real.exp (-q * y) * Real.exp (-(p - q) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (-(q * (s - y))) * Real.exp (-p * s) =
      Real.exp (q * y) * Real.exp (-(p + q) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq]
  calc
    (Real.exp (q * (s - y)) - Real.exp (-(q * (s - y)))) / 2 / q *
        Real.exp (-p * s) =
      (Real.exp (q * (s - y)) * Real.exp (-p * s) -
        Real.exp (-(q * (s - y))) * Real.exp (-p * s)) / (2 * q) := by
      field_simp [ne_of_gt hq]
    _ = _ := by rw [hm, hp]

private theorem cosh_exp_split (q p y s : ℝ) :
    Real.cosh (q * (s - y)) * Real.exp (-p * s) =
      (Real.exp (-q * y) * Real.exp (-(p - q) * s) +
        Real.exp (q * y) * Real.exp (-(p + q) * s)) / 2 := by
  have hm : Real.exp (q * (s - y)) * Real.exp (-p * s) =
      Real.exp (-q * y) * Real.exp (-(p - q) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hp : Real.exp (-(q * (s - y))) * Real.exp (-p * s) =
      Real.exp (q * y) * Real.exp (-(p + q) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq]
  calc
    (Real.exp (q * (s - y)) + Real.exp (-(q * (s - y)))) / 2 *
        Real.exp (-p * s) =
      (Real.exp (q * (s - y)) * Real.exp (-p * s) +
        Real.exp (-(q * (s - y))) * Real.exp (-p * s)) / 2 := by ring
    _ = _ := by rw [hm, hp]

/-- The upper-tail sinh kernel against a faster exponential forcing is
genuinely absolutely integrable. -/
theorem integrableOn_sinh_mul_exp {q p : ℝ} (hq : 0 < q) (hqp : q < p) (y : ℝ) :
    IntegrableOn
      (fun s : ℝ => Real.sinh (q * (s - y)) / q * Real.exp (-p * s)) (Ici y) := by
  have hm := (integrableOn_decay_exp (sub_pos.mpr hqp) y).const_mul
    (Real.exp (-q * y))
  have hp := (integrableOn_decay_exp (by linarith : 0 < p + q) y).const_mul
    (Real.exp (q * y))
  simpa only [IntegrableOn, sinh_exp_split hq, Pi.sub_apply] using
    (hm.sub hp).div_const (2 * q)

/-- Exact upper-tail sinh response, with the strict rate gap proved to give
the convergent improper integral. -/
theorem integral_sinh_mul_exp {q p : ℝ} (hq : 0 < q) (hqp : q < p) (y : ℝ) :
    (∫ s : ℝ in Ici y, Real.sinh (q * (s - y)) / q * Real.exp (-p * s)) =
      Real.exp (-p * y) / (p ^ 2 - q ^ 2) := by
  have hm := (integrableOn_decay_exp (sub_pos.mpr hqp) y).const_mul
    (Real.exp (-q * y))
  have hp := (integrableOn_decay_exp (by linarith : 0 < p + q) y).const_mul
    (Real.exp (q * y))
  have hem : Real.exp (-q * y) * Real.exp (-(p - q) * y) =
      Real.exp (-p * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hep : Real.exp (q * y) * Real.exp (-(p + q) * y) =
      Real.exp (-p * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [sinh_exp_split hq]
  rw [integral_div, integral_sub hm hp, integral_const_mul, integral_const_mul,
    integral_decay_exp (sub_pos.mpr hqp),
    integral_decay_exp (by linarith : 0 < p + q)]
  rw [← mul_div_assoc, ← mul_div_assoc, hem, hep]
  have hqne : q ≠ 0 := ne_of_gt hq
  have hmne : p - q ≠ 0 := ne_of_gt (sub_pos.mpr hqp)
  have hpne : p + q ≠ 0 := ne_of_gt (by linarith : 0 < p + q)
  have hdpos : 0 < (p - q) * (p + q) :=
    mul_pos (sub_pos.mpr hqp) (by linarith)
  have hdne : p ^ 2 - q ^ 2 ≠ 0 := ne_of_gt (by nlinarith only [hdpos])
  field_simp [hqne, hmne, hpne, hdne]
  ring

/-- The upper-tail cosh kernel against the same faster forcing also
converges absolutely. -/
theorem integrableOn_cosh_mul_exp {q p : ℝ} (hq : 0 < q) (hqp : q < p) (y : ℝ) :
    IntegrableOn
      (fun s : ℝ => Real.cosh (q * (s - y)) * Real.exp (-p * s)) (Ici y) := by
  have hm := (integrableOn_decay_exp (sub_pos.mpr hqp) y).const_mul
    (Real.exp (-q * y))
  have hp := (integrableOn_decay_exp (by linarith : 0 < p + q) y).const_mul
    (Real.exp (q * y))
  simpa only [IntegrableOn, cosh_exp_split, Pi.add_apply] using (hm.add hp).div_const 2

/-- Exact upper-tail cosh response. -/
theorem integral_cosh_mul_exp {q p : ℝ} (hq : 0 < q) (hqp : q < p) (y : ℝ) :
    (∫ s : ℝ in Ici y, Real.cosh (q * (s - y)) * Real.exp (-p * s)) =
      p * Real.exp (-p * y) / (p ^ 2 - q ^ 2) := by
  have hm := (integrableOn_decay_exp (sub_pos.mpr hqp) y).const_mul
    (Real.exp (-q * y))
  have hp := (integrableOn_decay_exp (by linarith : 0 < p + q) y).const_mul
    (Real.exp (q * y))
  have hem : Real.exp (-q * y) * Real.exp (-(p - q) * y) =
      Real.exp (-p * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hep : Real.exp (q * y) * Real.exp (-(p + q) * y) =
      Real.exp (-p * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [cosh_exp_split]
  rw [integral_div, integral_add hm hp, integral_const_mul, integral_const_mul,
    integral_decay_exp (sub_pos.mpr hqp),
    integral_decay_exp (by linarith : 0 < p + q)]
  rw [← mul_div_assoc, ← mul_div_assoc, hem, hep]
  have hmne : p - q ≠ 0 := ne_of_gt (sub_pos.mpr hqp)
  have hpne : p + q ≠ 0 := ne_of_gt (by linarith : 0 < p + q)
  have hdpos : 0 < (p - q) * (p + q) :=
    mul_pos (sub_pos.mpr hqp) (by linarith)
  have hdne : p ^ 2 - q ^ 2 ≠ 0 := ne_of_gt (by nlinarith only [hdpos])
  field_simp [hmne, hpne, hdne]
  ring

private theorem sinh_kernel_nonneg {q s y : ℝ} (hq : 0 < q) (hys : y ≤ s) :
    0 ≤ Real.sinh (q * (s - y)) / q := by
  exact div_nonneg
    (Real.sinh_nonneg_iff.mpr (mul_nonneg hq.le (sub_nonneg.mpr hys))) hq.le

private theorem sinh_mul_abs_le {q p M y s : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hys : y ≤ s) (hb : |f s| ≤ M * Real.exp (-p * s)) :
    |Real.sinh (q * (s - y)) / q * f s| ≤
      M * (Real.sinh (q * (s - y)) / q * Real.exp (-p * s)) := by
  rw [abs_mul, abs_of_nonneg (sinh_kernel_nonneg hq hys)]
  calc
    Real.sinh (q * (s - y)) / q * |f s| ≤
        Real.sinh (q * (s - y)) / q * (M * Real.exp (-p * s)) :=
      mul_le_mul_of_nonneg_left hb (sinh_kernel_nonneg hq hys)
    _ = _ := by ring

private theorem cosh_mul_abs_le {q p M y s : ℝ} {f : ℝ → ℝ}
    (hb : |f s| ≤ M * Real.exp (-p * s)) :
    |Real.cosh (q * (s - y)) * f s| ≤
      M * (Real.cosh (q * (s - y)) * Real.exp (-p * s)) := by
  rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
  calc
    Real.cosh (q * (s - y)) * |f s| ≤
        Real.cosh (q * (s - y)) * (M * Real.exp (-p * s)) :=
      mul_le_mul_of_nonneg_left hb (Real.cosh_pos _).le
    _ = _ := by ring

/-- An actual restricted measurable forcing and pointwise exponential bound
produce absolute integrability; no integrability premise is supplied. -/
theorem integrableOn_sinh_mul_of_bound {q p M y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hMeas : AEStronglyMeasurable f (volume.restrict (Ici y)))
    (hBound : ∀ s ∈ Ici y, |f s| ≤ M * Real.exp (-p * s)) :
    IntegrableOn (fun s : ℝ => Real.sinh (q * (s - y)) / q * f s) (Ici y) := by
  have hk : Continuous (fun s : ℝ => Real.sinh (q * (s - y)) / q) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => Real.sinh (q * (s - y)) / q * f s)
      (volume.restrict (Ici y)) := hk.aestronglyMeasurable.mul hMeas
  have hdom := (integrableOn_sinh_mul_exp hq hqp y).const_mul M
  have hnorm : ∀ᵐ s ∂volume.restrict (Ici y),
      ‖Real.sinh (q * (s - y)) / q * f s‖ ≤
        ‖M * (Real.sinh (q * (s - y)) / q * Real.exp (-p * s))‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hkpos := sinh_kernel_nonneg hq hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hM (mul_nonneg hkpos (Real.exp_pos _).le))]
    exact sinh_mul_abs_le hq hs (hBound s hs)
  simpa only [IntegrableOn] using hdom.mono hmeas hnorm

/-- Quantitative sinh convolution estimate, with convergence derived from
the actual forcing assumptions. No forcing values below y are constrained. -/
theorem abs_integral_sinh_mul_le {q p M y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hMeas : AEStronglyMeasurable f (volume.restrict (Ici y)))
    (hBound : ∀ s ∈ Ici y, |f s| ≤ M * Real.exp (-p * s)) :
    |∫ s : ℝ in Ici y, Real.sinh (q * (s - y)) / q * f s| ≤
      M * Real.exp (-p * y) / (p ^ 2 - q ^ 2) := by
  have hint := integrableOn_sinh_mul_of_bound hq hqp hM hMeas hBound
  have hdom : IntegrableOn
      (fun s : ℝ => M * (Real.sinh (q * (s - y)) / q * Real.exp (-p * s)))
      (Ici y) := by
    simpa only [IntegrableOn] using (integrableOn_sinh_mul_exp hq hqp y).const_mul M
  calc
    |∫ s : ℝ in Ici y, Real.sinh (q * (s - y)) / q * f s| =
        ‖∫ s : ℝ in Ici y, Real.sinh (q * (s - y)) / q * f s‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ s : ℝ in Ici y, ‖Real.sinh (q * (s - y)) / q * f s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ in Ici y,
        M * (Real.sinh (q * (s - y)) / q * Real.exp (-p * s)) := by
      apply setIntegral_mono_on hint.norm hdom measurableSet_Ici
      intro s hs
      rw [Real.norm_eq_abs]
      exact sinh_mul_abs_le hq hs (hBound s hs)
    _ = M * Real.exp (-p * y) / (p ^ 2 - q ^ 2) := by
      rw [integral_const_mul, integral_sinh_mul_exp hq hqp]
      exact (mul_div_assoc _ _ _).symm

/-- The cosh forcing convolution is absolutely integrable under the same
actual measurable forcing bound. -/
theorem integrableOn_cosh_mul_of_bound {q p M y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hMeas : AEStronglyMeasurable f (volume.restrict (Ici y)))
    (hBound : ∀ s ∈ Ici y, |f s| ≤ M * Real.exp (-p * s)) :
    IntegrableOn (fun s : ℝ => Real.cosh (q * (s - y)) * f s) (Ici y) := by
  have hk : Continuous (fun s : ℝ => Real.cosh (q * (s - y))) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => Real.cosh (q * (s - y)) * f s)
      (volume.restrict (Ici y)) := hk.aestronglyMeasurable.mul hMeas
  have hdom := (integrableOn_cosh_mul_exp hq hqp y).const_mul M
  have hnorm : ∀ᵐ s ∂volume.restrict (Ici y),
      ‖Real.cosh (q * (s - y)) * f s‖ ≤
        ‖M * (Real.cosh (q * (s - y)) * Real.exp (-p * s))‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hM (mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le))]
    exact cosh_mul_abs_le (hBound s hs)
  simpa only [IntegrableOn] using hdom.mono hmeas hnorm

/-- Quantitative cosh convolution estimate, with its integrability already
proved from the named forcing hypotheses. -/
theorem abs_integral_cosh_mul_le {q p M y : ℝ} {f : ℝ → ℝ}
    (hq : 0 < q) (hqp : q < p) (hM : 0 ≤ M)
    (hMeas : AEStronglyMeasurable f (volume.restrict (Ici y)))
    (hBound : ∀ s ∈ Ici y, |f s| ≤ M * Real.exp (-p * s)) :
    |∫ s : ℝ in Ici y, Real.cosh (q * (s - y)) * f s| ≤
      M * p * Real.exp (-p * y) / (p ^ 2 - q ^ 2) := by
  have hint := integrableOn_cosh_mul_of_bound hq hqp hM hMeas hBound
  have hdom : IntegrableOn
      (fun s : ℝ => M * (Real.cosh (q * (s - y)) * Real.exp (-p * s)))
      (Ici y) := by
    simpa only [IntegrableOn] using (integrableOn_cosh_mul_exp hq hqp y).const_mul M
  calc
    |∫ s : ℝ in Ici y, Real.cosh (q * (s - y)) * f s| =
        ‖∫ s : ℝ in Ici y, Real.cosh (q * (s - y)) * f s‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ s : ℝ in Ici y, ‖Real.cosh (q * (s - y)) * f s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ in Ici y,
        M * (Real.cosh (q * (s - y)) * Real.exp (-p * s)) := by
      apply setIntegral_mono_on hint.norm hdom measurableSet_Ici
      intro s hs
      rw [Real.norm_eq_abs]
      exact cosh_mul_abs_le (hBound s hs)
    _ = M * p * Real.exp (-p * y) / (p ^ 2 - q ^ 2) := by
      rw [integral_const_mul, integral_cosh_mul_exp hq hqp]
      ring

end GiantVortex.RightGreen

end
