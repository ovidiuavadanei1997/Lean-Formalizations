module

public import GiantVortex.WeberActualKernelBounds
public import GiantVortex.LeftlineModelRowsV1
public import GiantVortex.PrivateGaussianMomentsBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal actual-D perturbation rows, with the common Gaussian majorant
and its small mass produced before any integral operator is constructed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlinePerturbationGaussianRowsV1

open WeberActualModelKernel

/-- The actual positive-sign perturbation row after input reflection and shift. -/
@[expose] noncomputable def shiftedPerturbationRow {κ X : ℝ}
    (D : C(Iic (-κ), ℝ)) (q : C(Iic (-X), ℝ)) (y : Ici X) (t : ℝ) : ℝ :=
  kernel D (-(y : ℝ)) (-(X + t)) * clamp q (-(X + t))

/-- The actual row is zero on and before its causal diagonal. -/
theorem shiftedPerturbationRow_zero_of_le {κ X : ℝ}
    (D : C(Iic (-κ), ℝ)) (q : C(Iic (-X), ℝ))
    (y : Ici X) {t : ℝ} (ht : t ≤ (y : ℝ) - X) :
    shiftedPerturbationRow D q y t = 0 := by
  have hle : X + t ≤ (y : ℝ) := by linarith only [ht]
  by_cases he : X + t = (y : ℝ)
  · simp only [shiftedPerturbationRow, he, kernel_diagonal, zero_mul]
  · have hlt : -(y : ℝ) < -(X + t) := neg_lt_neg (lt_of_le_of_ne hle he)
    simp only [shiftedPerturbationRow, kernel_eq_zero_of_lt D hlt, zero_mul]

/-- Actual model comparison and the source Gaussian perturbation bound
produce a parameter-independent integrable row majorant. -/
theorem abs_shiftedPerturbationRow_le {ν κ X Q c : ℝ}
    (hν : 0 < ν) (hκ : 1 ≤ κ) (hcut : 2 * ν ≤ κ ^ 2) (hX : κ ≤ X)
    (D : C(Iic (-κ), ℝ))
    (hD : ∀ z : Iic (-κ),
      (5 / 7 : ℝ) * PrivateWeberModelKernel.weight ν z ≤ D z ∧
      0 < D z ∧ D z ≤ (9 / 7 : ℝ) * PrivateWeberModelKernel.weight ν z)
    (q : C(Iic (-X), ℝ))
    (hq : ∀ z : Iic (-X), |q z| ≤ Q * Real.exp (-c * (z : ℝ) ^ 2))
    (y : Ici X) {t : ℝ} (ht : 0 ≤ t) :
    |shiftedPerturbationRow D q y t| ≤ 16 * Q * Real.exp (-c * (X + t) ^ 2) := by
  have hsin : -(X + t) ≤ -X := neg_le_neg (le_add_of_nonneg_right ht)
  have hsk : -(X + t) ≤ -κ := hsin.trans (neg_le_neg hX)
  have hyk : -(y : ℝ) ≤ -κ := neg_le_neg (hX.trans y.property)
  have hk := kernel_le_weight hν hκ hcut D hD hsk hyk
  have hsqrt : 1 ≤ Real.sqrt (1 + (-(X + t)) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg (-(X + t))])
  have hkle : kernel D (-(y : ℝ)) (-(X + t)) ≤ 16 := by
    apply hk.trans
    exact (div_le_iff₀ (zero_lt_one.trans_le hsqrt)).2 (by linarith only [hsqrt])
  have hqbound := hq ⟨-(X + t), hsin⟩
  rw [shiftedPerturbationRow, abs_mul, abs_of_nonneg (kernel_nonneg D _ _),
    clamp_apply q hsin]
  calc
    kernel D (-(y : ℝ)) (-(X + t)) * |q ⟨-(X + t), hsin⟩| ≤
        16 * (Q * Real.exp (-c * (-(X + t)) ^ 2)) :=
      mul_le_mul hkle hqbound (abs_nonneg _) (by norm_num)
    _ = _ := by rw [neg_sq]; ring

/-- The common Gaussian majorant has actual L1 on its full declared input ray. -/
theorem gaussian_majorant_integrable {X Q c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => 16 * Q * Real.exp (-c * (X + t) ^ 2)) (Ici 0) := by
  have hi : IntegrableOn (fun s : ℝ => 16 * Q * Real.exp (-c * s ^ 2))
      (Ici (X + 0)) := (integrable_exp_neg_mul_sq hc).const_mul (16 * Q) |>.integrableOn
  exact LeftlineModelRowsV1.integrableOn_Ici_add_left X 0 hi

/-- Its mass is exactly a constant times the actual positive Gaussian tail. -/
theorem gaussian_majorant_mass (X Q c : ℝ) :
    (∫ t : ℝ in Ici 0, 16 * Q * Real.exp (-c * (X + t) ^ 2)) =
      16 * Q * PrivateGaussianMoments.zeroth 0 c X := by
  rw [LeftlineModelRowsV1.integral_Ici_add_left
    (fun s : ℝ => 16 * Q * Real.exp (-c * s ^ 2)) X 0, add_zero, integral_const_mul]
  simp only [PrivateGaussianMoments.zeroth, PrivateGaussianMoments.density,
    Real.rpow_zero, one_mul]

/-- One Gaussian-tail cutoff is chosen before all rows and parameters. Its
arbitrary floor can contain the model ray and every prior source cutoff. -/
theorem exists_small_gaussian_majorant (Q c Xmin ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ Xmin ≤ X ∧
      IntegrableOn (fun t : ℝ => 16 * Q * Real.exp (-c * (X + t) ^ 2)) (Ici 0) ∧
      (∫ t : ℝ in Ici 0, 16 * Q * Real.exp (-c * (X + t) ^ 2)) < ε := by
  have hlim : Tendsto (fun X : ℝ => 16 * Q * PrivateGaussianMoments.zeroth 0 c X)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (PrivateGaussianMoments.zeroth_tendsto_zero 0 hc).const_mul (16 * Q)
  obtain ⟨X, hsmall, hfloor⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max 1 Xmin))).exists
  refine ⟨X, (le_max_left _ _).trans hfloor, (le_max_right _ _).trans hfloor,
    gaussian_majorant_integrable hc, ?_⟩
  rw [gaussian_majorant_mass]
  exact hsmall

end GiantVortex.LeftlinePerturbationGaussianRowsV1

end
