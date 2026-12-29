module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional ordinary integration estimates. Their constants precede the
input function. The canonical compact-family application supplies every
integrability and envelope premise from proved predecessors. UNELABORATED. -/

public section

open Set MeasureTheory

namespace GiantVortex.UniformPlanarDensity

theorem exists_common_first_moment_bound {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ,
      Integrable (fun y : ℝ => |y| * g y) →
      (∀ y : ℝ, y ≤ -1 → g y ≤ B * Real.exp (-c * y ^ 2)) →
      (∀ y ∈ Icc (-1 : ℝ) 1, g y ≤ B) →
      (∀ y : ℝ, 1 ≤ y → g y ≤ B * Real.exp (-c * y)) →
      (∫ y : ℝ, |y| * g y) ≤ C := by
  let kL : ℝ → ℝ := (Iic (-1 : ℝ)).indicator
    (fun y : ℝ => ‖y * Real.exp (-c * y ^ 2)‖)
  let kM : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => 1)
  let kR : ℝ → ℝ := (Ici (1 : ℝ)).indicator
    (fun y : ℝ => y * Real.exp (-c * y))
  let q : ℝ → ℝ := fun y => B * (kL y + kM y + kR y)
  have hL : Integrable kL :=
    ((integrable_mul_exp_neg_mul_sq hc).norm).indicator measurableSet_Iic
  have hM : Integrable kM := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrableOn_const measure_Icc_lt_top.ne
  have hRlocal : IntegrableOn (fun y : ℝ => y * Real.exp (-c * y))
      (Ici (1 : ℝ)) := by
    have hh := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (1 : ℝ)) (b := c)
      (by norm_num) (by norm_num) hc
    simp only [Real.rpow_one] at hh
    exact hh.mono_set
      (fun y hy => by change 1 ≤ y at hy; change 0 < y; linarith only [hy])
  have hR : Integrable kR := hRlocal.integrable_indicator measurableSet_Ici
  have hq : Integrable q := ((hL.add hM).add hR).const_mul B
  have hL0 (y : ℝ) : 0 ≤ kL y := by
    by_cases hy : y ∈ Iic (-1 : ℝ)
    · simpa only [kL, indicator_of_mem hy] using
        (norm_nonneg (y * Real.exp (-c * y ^ 2)))
    · simp only [kL, indicator_of_notMem hy, le_refl]
  have hM0 (y : ℝ) : 0 ≤ kM y := by
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · simp only [kM, indicator_of_mem hy, zero_le_one]
    · simp only [kM, indicator_of_notMem hy, le_refl]
  have hR0 (y : ℝ) : 0 ≤ kR y := by
    by_cases hy : y ∈ Ici (1 : ℝ)
    · simp only [kR, indicator_of_mem hy]
      exact mul_nonneg (le_trans (by norm_num) hy) (Real.exp_pos _).le
    · simp only [kR, indicator_of_notMem hy, le_refl]
  refine ⟨|∫ y : ℝ, q y| + 1, by positivity, ?_⟩
  intro g hg hleft hmiddle hright
  have hpoint (y : ℝ) : |y| * g y ≤ q y := by
    by_cases hyL : y ≤ -1
    · have hbase := mul_le_mul_of_nonneg_left (hleft y hyL) (abs_nonneg y)
      have hk : kL y = ‖y * Real.exp (-c * y ^ 2)‖ := by
        simp only [kL, indicator_of_mem (show y ∈ Iic (-1 : ℝ) from hyL)]
      have hexact : |y| * (B * Real.exp (-c * y ^ 2)) =
          B * ‖y * Real.exp (-c * y ^ 2)‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        ring
      rw [hexact] at hbase
      dsimp only [q]
      rw [hk]
      nlinarith only [hbase, mul_nonneg hB (hM0 y), mul_nonneg hB (hR0 y)]
    · by_cases hyR : 1 ≤ y
      · have hy0 : 0 ≤ y := le_trans (by norm_num) hyR
        have hbase := mul_le_mul_of_nonneg_left (hright y hyR) hy0
        have hk : kR y = y * Real.exp (-c * y) := by
          simp only [kR, indicator_of_mem (show y ∈ Ici (1 : ℝ) from hyR)]
        rw [abs_of_nonneg hy0]
        dsimp only [q]
        rw [hk]
        nlinarith only [hbase, mul_nonneg hB (hL0 y), mul_nonneg hB (hM0 y)]
      · have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨(lt_of_not_ge hyL).le, (lt_of_not_ge hyR).le⟩
        have hbase := mul_le_mul_of_nonneg_left (hmiddle y hy) (abs_nonneg y)
        have habs : |y| ≤ (1 : ℝ) := abs_le.mpr hy
        have hunit := mul_le_mul_of_nonneg_right habs hB
        have hk : kM y = 1 := by simp only [kM, indicator_of_mem hy]
        dsimp only [q]
        rw [hk]
        nlinarith only [hbase, hunit, mul_nonneg hB (hL0 y), mul_nonneg hB (hR0 y)]
  have hI := integral_mono_ae hg hq (Filter.Eventually.of_forall hpoint)
  linarith only [hI, le_abs_self (∫ y : ℝ, q y)]

theorem exists_common_gaussian_left_mass_bound {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ, Integrable g →
      (∀ y : ℝ, y ≤ -1 → g y ≤ B * Real.exp (-c * y ^ 2)) →
      ∀ M : ℝ, 1 ≤ M →
        (∫ y : ℝ in Iic (-M), g y) ≤ C * Real.exp (-(c / 2) * M ^ 2) := by
  let I : ℝ := ∫ y : ℝ, Real.exp (-(c / 2) * y ^ 2)
  let C : ℝ := |B * I| + 1
  have hBC : B * I ≤ C := by dsimp only [C]; linarith only [le_abs_self (B * I)]
  have hGauss : Integrable (fun y : ℝ => Real.exp (-(c / 2) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos hc)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro g hg hleft M hM
  let E : ℝ := Real.exp (-(c / 2) * M ^ 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hmajor : Integrable (fun y : ℝ => (B * E) *
      Real.exp (-(c / 2) * y ^ 2)) := hGauss.const_mul (B * E)
  have hpoint : ∀ y ∈ Iic (-M), g y ≤
      (B * E) * Real.exp (-(c / 2) * y ^ 2) := by
    intro y hy
    have hM0 : 0 ≤ M := le_trans (by norm_num) hM
    have hmy : M ≤ -y := by change y ≤ -M at hy; linarith only [hy]
    have hy0 : 0 ≤ -y := hM0.trans hmy
    have hsq : M ^ 2 ≤ y ^ 2 := by
      simpa only [neg_sq] using (sq_le_sq₀ hM0 hy0).mpr hmy
    have hproduct := mul_nonneg (half_pos hc).le (sub_nonneg.mpr hsq)
    have hexponent : -c * y ^ 2 ≤ -(c / 2) * M ^ 2 + -(c / 2) * y ^ 2 := by
      nlinarith only [hproduct]
    have hexp := Real.exp_le_exp.mpr hexponent
    rw [Real.exp_add] at hexp
    have hyle : y ≤ -1 := by change y ≤ -M at hy; linarith only [hy, hM]
    calc
      g y ≤ B * Real.exp (-c * y ^ 2) := hleft y hyle
      _ ≤ B * (E * Real.exp (-(c / 2) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp hB
      _ = (B * E) * Real.exp (-(c / 2) * y ^ 2) := by ring
  have htail := setIntegral_mono_on hg.integrableOn hmajor.integrableOn
    measurableSet_Iic hpoint
  have hwhole := setIntegral_le_integral (s := Iic (-M)) hmajor
    (Filter.Eventually.of_forall fun y : ℝ =>
      mul_nonneg (mul_nonneg hB hE) (Real.exp_pos _).le)
  have hbound := htail.trans hwhole
  rw [integral_const_mul] at hbound
  calc
    (∫ y : ℝ in Iic (-M), g y) ≤ (B * E) * I := hbound
    _ = (B * I) * E := by ring
    _ ≤ C * E := mul_le_mul_of_nonneg_right hBC hE

end GiantVortex.UniformPlanarDensity

end
