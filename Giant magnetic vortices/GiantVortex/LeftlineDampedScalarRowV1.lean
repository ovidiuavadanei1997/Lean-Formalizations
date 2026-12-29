module

public import GiantVortex.LeftlineActualKernelParameterContinuityV1
public import GiantVortex.PrivateGaussianMomentsBasic
public import GiantVortex.LeftlineModelRowsV1
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar response row after extracting a common output Gaussian.
Causality moves the output damping to the input and gives one genuine L1
majorant. No parameter continuity of an undamped Green operator is assumed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineDampedScalarRowV1

open WeberActualModelKernel ActualKernelParameterContinuity

@[expose] noncomputable def dampedScalarRow {Y : ℝ}
    (D q : C(Iic (-Y), ℝ)) (d : ℝ) (r : Ici Y) (t : ℝ) : ℝ :=
  kernel D (-(r : ℝ)) (-(Y + t)) * clamp q (-(Y + t)) *
    exp (d * (r : ℝ) ^ 2)

theorem dampedScalarRow_zero_of_le {Y : ℝ}
    (D q : C(Iic (-Y), ℝ)) (d : ℝ) (r : Ici Y) {t : ℝ}
    (ht : t ≤ (r : ℝ) - Y) : dampedScalarRow D q d r t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · have hneg : -(r : ℝ) < -(Y + t) := by linarith only [hlt]
    rw [dampedScalarRow, kernel_eq_zero_of_lt D hneg, zero_mul, zero_mul]
  · have he : -(Y + t) = -(r : ℝ) := by linarith only [heq]
    rw [dampedScalarRow, he, kernel_diagonal, zero_mul, zero_mul]

theorem dampedScalarRow_joint_continuous {A : Type*} [TopologicalSpace A]
    {Y : ℝ} (D q : A → C(Iic (-Y), ℝ))
    (hD : Continuous (fun p : A × Iic (-Y) => D p.1 p.2))
    (hq : Continuous (fun p : A × Iic (-Y) => q p.1 p.2))
    (hpos : ∀ a x, 0 < D a x) (d : ℝ) :
    Continuous (fun p : A × (Ici Y × Ici (0 : ℝ)) =>
      dampedScalarRow (D p.1) (q p.1) d p.2.1 p.2.2) := by
  have hs : Continuous (fun p : A × (Ici Y × Ici (0 : ℝ)) => Y + (p.2.2 : ℝ)) :=
    continuous_const.add (continuous_subtype_val.comp continuous_snd.snd)
  have hr : Continuous (fun p : A × (Ici Y × Ici (0 : ℝ)) => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hk := (kernel_family_joint_continuous D hD hpos).comp
    (continuous_fst.prodMk (hr.neg.prodMk hs.neg))
  have hc := (clamp_family_joint_continuous q hq).comp (continuous_fst.prodMk hs.neg)
  exact (hk.mul hc).mul ((continuous_const.mul (hr.pow 2)).rexp)

/-- On the causal triangle, r²≤s² lets the output exponential consume at
most half of the supplied input Gaussian. The other triangle is exactly zero. -/
theorem dampedScalarRow_abs_le {Y C Q d : ℝ} (hY : 1 ≤ Y)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (D q : C(Iic (-Y), ℝ))
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C)
    (hq : ∀ s : Ici Y, |clamp q (-(s : ℝ))| ≤ Q * exp (-(2 * d) * (s : ℝ) ^ 2))
    (r : Ici Y) {t : ℝ} (ht : 0 ≤ t) :
    |dampedScalarRow D q d r t| ≤ C * Q * exp (-d * (Y + t) ^ 2) := by
  let s : ℝ := Y + t
  have hs : Y ≤ s := le_add_of_nonneg_right ht
  have hspos : 0 < s := zero_lt_one.trans_le (hY.trans hs)
  have hrpos : 0 < (r : ℝ) := zero_lt_one.trans_le (hY.trans r.property)
  by_cases hrs : (r : ℝ) ≤ s
  · have hsq : (r : ℝ) ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hrpos.le hspos.le).2 hrs
    have hkernel := hK (-(r : ℝ)) (-s) (neg_le_neg r.property) (neg_le_neg hs)
    have hgauss : exp (-(2 * d) * s ^ 2) * exp (d * (r : ℝ) ^ 2) ≤
        exp (-d * s ^ 2) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have hdsq := mul_le_mul_of_nonneg_left hsq hd
      linarith only [hdsq]
    rw [dampedScalarRow, abs_mul, abs_mul,
      abs_of_nonneg (kernel_nonneg D _ _), abs_of_pos (exp_pos _)]
    calc
      _ ≤ C * (Q * exp (-(2 * d) * s ^ 2)) * exp (d * (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hkernel (hq ⟨s, hs⟩) (abs_nonneg _) hC) (exp_pos _).le
      _ = C * Q * (exp (-(2 * d) * s ^ 2) * exp (d * (r : ℝ) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgauss (mul_nonneg hC hQ)
  · have ht' : t ≤ (r : ℝ) - Y := by
      have hsr : s < (r : ℝ) := lt_of_not_ge hrs
      dsimp only [s] at hsr
      linarith only [hsr]
    rw [dampedScalarRow_zero_of_le D q d r ht', abs_zero]
    exact mul_nonneg (mul_nonneg hC hQ) (exp_pos _).le

/-- The uniform Gaussian majorant has actual L1 and its literal tail mass. -/
theorem gaussian_integrable_and_mass {Y B d : ℝ}
    (hY : 0 < Y) (hB : 0 ≤ B) (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => B * exp (-d * (Y + t) ^ 2)) (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ B * exp (-d * (Y + t) ^ 2)) ∧
      (∫ t : ℝ in Ici 0, B * exp (-d * (Y + t) ^ 2)) =
        B * PrivateGaussianMoments.zeroth 0 d Y := by
  have hden : (fun s : ℝ => B * exp (-d * s ^ 2)) =
      (fun s : ℝ => B * PrivateGaussianMoments.density 0 d s) := by
    funext s
    simp only [PrivateGaussianMoments.density, rpow_zero, one_mul]
  have hi : IntegrableOn (fun s : ℝ => B * exp (-d * s ^ 2)) (Ici Y) := by
    rw [hden]
    exact (PrivateGaussianMoments.density_integrableOn 0 hd hY).const_mul B
  refine ⟨LeftlineModelRowsV1.integrableOn_Ici_add_left Y 0 (by simpa only [add_zero] using hi),
    fun _ => mul_nonneg hB (exp_pos _).le, ?_⟩
  rw [LeftlineModelRowsV1.integral_Ici_add_left
    (fun s : ℝ => B * exp (-d * s ^ 2)) Y 0, add_zero, hden, integral_const_mul]
  rfl

/-- One cutoff makes the actual majorant mass small before all parameters. -/
theorem exists_small_gaussian (B d Ymin ε : ℝ)
    (hB : 0 ≤ B) (hd : 0 < d) (hε : 0 < ε) :
    ∃ Y : ℝ, 1 ≤ Y ∧ Ymin ≤ Y ∧
      IntegrableOn (fun t : ℝ => B * exp (-d * (Y + t) ^ 2)) (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ B * exp (-d * (Y + t) ^ 2)) ∧
      (∫ t : ℝ in Ici 0, B * exp (-d * (Y + t) ^ 2)) < ε := by
  have hlim : Tendsto (fun Y : ℝ => B * PrivateGaussianMoments.zeroth 0 d Y)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (PrivateGaussianMoments.zeroth_tendsto_zero 0 hd).const_mul B
  obtain ⟨Y, hsmall, hfloor⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max 1 Ymin))).exists
  have hY : 1 ≤ Y := (le_max_left _ _).trans hfloor
  have hactual := gaussian_integrable_and_mass (zero_lt_one.trans_le hY) hB hd
  refine ⟨Y, hY, (le_max_right _ _).trans hfloor, hactual.1, hactual.2.1, ?_⟩
  rw [hactual.2.2]
  exact hsmall

end GiantVortex.LeftlineDampedScalarRowV1

end
