module

public import GiantVortex.CoupledJostOperator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal normalized kernels on genuine typed rays. Complete-row bounds
are derived from actual coefficient data, including at coincident masses. -/

public section

open Set
open scoped BigOperators BoundedContinuousFunction

namespace GiantVortex.CoupledJostKernel

/-- The actual weighted coefficient, only on its supplied source ray. -/
@[expose] noncomputable def weightedCoefficient {Y : ℝ}
    (d : CoupledJostOperator.Data Y) (i k : Fin 2) (s : Ici Y) : ℝ :=
  d.Q i k s * Real.exp ((d.r i - d.r k) * (s : ℝ))

theorem weightedCoefficient_apply {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (i k : Fin 2) (s : Ici Y) :
    weightedCoefficient d i k s = d.Q i k s * Real.exp ((d.r i - d.r k) * (s : ℝ)) := rfl

/-- The row estimate includes the whole sum, without an extra dimension factor. -/
theorem weighted_row_le {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (i : Fin 2) (s : Ici Y) :
    (∑ k : Fin 2, |weightedCoefficient d i k s|) ≤
      d.M * Real.exp (-d.σ * (s : ℝ)) := by
  simpa only [weightedCoefficient, abs_mul, abs_of_pos (Real.exp_pos _)] using d.row_bound i s

/-- The sinh position kernel at a valid source point and nonnegative increment. -/
@[expose] noncomputable def sinhKernel {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (i k : Fin 2) (y : Ici Y) (t : Ici (0 : ℝ)) : ℝ :=
  (Real.sinh (d.m i * (t : ℝ)) / d.m i * Real.exp (-d.r i * (t : ℝ))) *
    weightedCoefficient d i k ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩

/-- The corresponding cosh velocity kernel on exactly the same guarded carrier. -/
@[expose] noncomputable def coshKernel {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (i k : Fin 2) (y : Ici Y) (t : Ici (0 : ℝ)) : ℝ :=
  (Real.cosh (d.m i * (t : ℝ)) * Real.exp (-d.r i * (t : ℝ))) *
    weightedCoefficient d i k ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩

/-- Complete source kernel formula, including both spatial exponents. -/
theorem sinhKernel_apply {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (i k : Fin 2) (y : Ici Y) (t : Ici (0 : ℝ)) :
    sinhKernel d i k y t = Real.sinh (d.m i * (t : ℝ)) / d.m i *
      Real.exp ((d.r i - d.r k) * (y : ℝ) - d.r k * (t : ℝ)) *
      d.Q i k ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩ := by
  have he : Real.exp (-d.r i * (t : ℝ)) *
      Real.exp ((d.r i - d.r k) * ((y : ℝ) + (t : ℝ))) =
      Real.exp ((d.r i - d.r k) * (y : ℝ) - d.r k * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [sinhKernel, weightedCoefficient]
  calc
    _ = (Real.sinh (d.m i * (t : ℝ)) / d.m i) *
        (Real.exp (-d.r i * (t : ℝ)) *
          Real.exp ((d.r i - d.r k) * ((y : ℝ) + (t : ℝ)))) *
        d.Q i k ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩ := by ring
    _ = _ := by rw [he]

/-- Complete corresponding formula for the differentiated integral kernel. -/
theorem coshKernel_apply {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (i k : Fin 2) (y : Ici Y) (t : Ici (0 : ℝ)) :
    coshKernel d i k y t = Real.cosh (d.m i * (t : ℝ)) *
      Real.exp ((d.r i - d.r k) * (y : ℝ) - d.r k * (t : ℝ)) *
      d.Q i k ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩ := by
  have he : Real.exp (-d.r i * (t : ℝ)) *
      Real.exp ((d.r i - d.r k) * ((y : ℝ) + (t : ℝ))) =
      Real.exp ((d.r i - d.r k) * (y : ℝ) - d.r k * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [coshKernel, weightedCoefficient]
  calc
    _ = Real.cosh (d.m i * (t : ℝ)) *
        (Real.exp (-d.r i * (t : ℝ)) *
          Real.exp ((d.r i - d.r k) * ((y : ℝ) + (t : ℝ)))) *
        d.Q i k ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩ := by ring
    _ = _ := by rw [he]

/-- The scalar sinh factor uses only a positive mass and r>=m, not a gap. -/
theorem sinh_factor_bounds {m r t : ℝ} (hm : 0 < m) (hr : m ≤ r) (ht : 0 ≤ t) :
    0 ≤ Real.sinh (m * t) / m * Real.exp (-r * t) ∧
      Real.sinh (m * t) / m * Real.exp (-r * t) ≤ 1 / (2 * m) := by
  have hs : 0 ≤ Real.sinh (m * t) := Real.sinh_nonneg_iff.mpr (mul_nonneg hm.le ht)
  have hSplit : Real.sinh (m * t) * Real.exp (-r * t) =
      (Real.exp ((m - r) * t) - Real.exp (-(m + r) * t)) / 2 := by
    have he1 : Real.exp (m * t) * Real.exp (-r * t) = Real.exp ((m - r) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp (-(m * t)) * Real.exp (-r * t) = Real.exp (-(m + r) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.sinh_eq]
    calc
      _ = (Real.exp (m * t) * Real.exp (-r * t) -
        Real.exp (-(m * t)) * Real.exp (-r * t)) / 2 := by ring
      _ = _ := by rw [he1, he2]
  have he1 : Real.exp ((m - r) * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) ht)
  have hHalf : Real.sinh (m * t) * Real.exp (-r * t) ≤ (1 / 2 : ℝ) := by
    nlinarith [Real.exp_pos (-(m + r) * t)]
  refine ⟨mul_nonneg (div_nonneg hs hm.le) (Real.exp_pos _).le, ?_⟩
  calc
    Real.sinh (m * t) / m * Real.exp (-r * t) =
        (Real.sinh (m * t) * Real.exp (-r * t)) / m := by ring
    _ ≤ (1 / 2 : ℝ) / m := div_le_div_of_nonneg_right hHalf hm.le
    _ = 1 / (2 * m) := by field_simp [ne_of_gt hm]

/-- The cosh factor has a bound independent even of the positive mass size. -/
theorem cosh_factor_bounds {m r t : ℝ} (hm : 0 < m) (hr : m ≤ r) (ht : 0 ≤ t) :
    0 ≤ Real.cosh (m * t) * Real.exp (-r * t) ∧
      Real.cosh (m * t) * Real.exp (-r * t) ≤ 1 := by
  have he1 : Real.exp ((m - r) * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) ht)
  have he2 : Real.exp (-(m + r) * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hSplit : Real.cosh (m * t) * Real.exp (-r * t) =
      (Real.exp ((m - r) * t) + Real.exp (-(m + r) * t)) / 2 := by
    have h1 : Real.exp (m * t) * Real.exp (-r * t) = Real.exp ((m - r) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(m * t)) * Real.exp (-r * t) = Real.exp (-(m + r) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.cosh_eq]
    calc
      _ = (Real.exp (m * t) * Real.exp (-r * t) +
        Real.exp (-(m * t)) * Real.exp (-r * t)) / 2 := by ring
      _ = _ := by rw [h1, h2]
  exact ⟨mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le, by linarith⟩

/-- One common positive mass lower bound gives the entire sinh row majorant. -/
theorem sinh_row_bound {Y mStar : ℝ} (d : CoupledJostOperator.Data Y)
    (hmStar : 0 < mStar) (hmLower : ∀ i, mStar ≤ d.m i)
    (i : Fin 2) (y : Ici Y) (t : Ici (0 : ℝ)) :
    (∑ k : Fin 2, |sinhKernel d i k y t|) ≤
      (d.M / (2 * mStar)) * Real.exp (-d.σ * (y : ℝ)) * Real.exp (-d.σ * (t : ℝ)) := by
  let s : Ici Y := ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩
  have hf := sinh_factor_bounds (d.rate_pos i) (d.weight_ge i) t.property
  have hm : 1 / (2 * d.m i) ≤ 1 / (2 * mStar) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [hmLower i])
  have hRow := weighted_row_le d i s
  have he : Real.exp (-d.σ * (s : ℝ)) =
      Real.exp (-d.σ * (y : ℝ)) * Real.exp (-d.σ * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [s]
    ring
  calc
    (∑ k : Fin 2, |sinhKernel d i k y t|) =
        (Real.sinh (d.m i * (t : ℝ)) / d.m i * Real.exp (-d.r i * (t : ℝ))) *
          ∑ k : Fin 2, |weightedCoefficient d i k s| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [sinhKernel, abs_mul, abs_of_nonneg hf.1]
    _ ≤ (1 / (2 * mStar)) * (d.M * Real.exp (-d.σ * (s : ℝ))) :=
      mul_le_mul (hf.2.trans hm) hRow (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (by positivity)
    _ = _ := by rw [he]; ring

/-- The complete cosh row uses the same gain and no stable-stable gap. -/
theorem cosh_row_bound {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (i : Fin 2) (y : Ici Y) (t : Ici (0 : ℝ)) :
    (∑ k : Fin 2, |coshKernel d i k y t|) ≤
      d.M * Real.exp (-d.σ * (y : ℝ)) * Real.exp (-d.σ * (t : ℝ)) := by
  let s : Ici Y := ⟨(y : ℝ) + (t : ℝ), le_trans y.property (le_add_of_nonneg_right t.property)⟩
  have hf := cosh_factor_bounds (d.rate_pos i) (d.weight_ge i) t.property
  have hRow := weighted_row_le d i s
  have he : Real.exp (-d.σ * (s : ℝ)) =
      Real.exp (-d.σ * (y : ℝ)) * Real.exp (-d.σ * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [s]
    ring
  calc
    (∑ k : Fin 2, |coshKernel d i k y t|) =
        (Real.cosh (d.m i * (t : ℝ)) * Real.exp (-d.r i * (t : ℝ))) *
          ∑ k : Fin 2, |weightedCoefficient d i k s| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [coshKernel, abs_mul, abs_of_nonneg hf.1]
    _ ≤ 1 * (d.M * Real.exp (-d.σ * (s : ℝ))) :=
      mul_le_mul hf.2 hRow (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
    _ = _ := by rw [he]; ring

end GiantVortex.CoupledJostKernel

end
