module

public import GiantVortex.SecondOrderGronwall
public import GiantVortex.RadialLocalEquationBounds
public import GiantVortex.ScalarIntervalDerivativeBounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The manuscript local-bound argument: magnetic Gronwall, a scalar
mean-value point, the scalar integrating factor, and the two equations. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem exists_local_c2_bound (M L B : ℝ) (hM : 0 ≤ M) (hML : M + 1 ≤ L) (hB : 0 < B) :
    ∃ C > 0, ∀ R : ℝ, 2 * L ≤ R → ∀ β : ℝ, 0 ≤ β → β ≤ 4 →
      ∀ φ Γ : ℝ → ℝ,
      (∀ y ∈ Icc (-L) M, ContDiffAt ℝ 2 φ y) →
      (∀ y ∈ Icc (-L) M, ContDiffAt ℝ 2 Γ y) →
      (∀ y ∈ Icc (-L) M, 0 ≤ φ y ∧ φ y ≤ 1) →
      (∀ y ∈ Icc (-L) M, deriv (deriv φ) y + (R + y)⁻¹ * deriv φ y =
        Γ y ^ 2 * φ y + β * φ y * (φ y ^ 2 - 1)) →
      (∀ y ∈ Icc (-L) M, deriv (deriv Γ) y + (R + y)⁻¹ * deriv Γ y -
        ((R + y)⁻¹) ^ 2 * Γ y = 2 * Γ y * φ y ^ 2) →
      max |Γ (-L)| |deriv Γ (-L)| ≤ B →
      ∀ y ∈ Icc (-M) M,
        |φ y| ≤ C ∧ |Γ y| ≤ C ∧ |deriv φ y| ≤ C ∧ |deriv Γ y| ≤ C ∧
          |deriv (deriv φ) y| ≤ C ∧ |deriv (deriv Γ) y| ≤ C := by
  let G : ℝ := B * Real.exp (4 * (M + L))
  have hG : 0 < G := mul_pos hB (Real.exp_pos _)
  let H : ℝ := G ^ 2 + 4
  have hH : 0 < H := by dsimp [H]; positivity
  let P : ℝ := 4 * (1 + (2 * M + 1) * H)
  have hP : 0 < P := by dsimp [P]; positivity
  let C : ℝ := 1 + 5 * G + P + H
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R hRL β hβ0 hβ4 φ Γ hφC hΓC hcap hφeq hΓeq hinit
  have hL1 : 1 ≤ L := by linarith only [hM, hML]
  have hpos : ∀ y ∈ Icc (-L) M, 1 ≤ R + y := by
    intro y hy
    linarith only [hL1, hRL, hy.1]
  have hrec : ∀ y ∈ Icc (-L) M, 0 ≤ (R + y)⁻¹ ∧ (R + y)⁻¹ ≤ 1 := by
    intro y hy
    refine ⟨inv_nonneg.mpr (zero_le_one.trans (hpos y hy)), ?_⟩
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one (hpos y hy)
  have hφc : ContinuousOn φ (Icc (-L) M) := fun y hy => (hφC y hy).continuousAt.continuousWithinAt
  have hΓc : ContinuousOn Γ (Icc (-L) M) := fun y hy => (hΓC y hy).continuousAt.continuousWithinAt
  have hφd : ∀ y ∈ Icc (-L) M, ContDiffAt ℝ 1 (deriv φ) y :=
    fun y hy => (hφC y hy).derivWithin (by norm_num)
  have hΓd : ∀ y ∈ Icc (-L) M, ContDiffAt ℝ 1 (deriv Γ) y :=
    fun y hy => (hΓC y hy).derivWithin (by norm_num)
  have hΓdc : ContinuousOn (deriv Γ) (Icc (-L) M) :=
    fun y hy => (hΓd y hy).continuousAt.continuousWithinAt
  have hΓ2 : ∀ y ∈ Icc (-L) M, |deriv (deriv Γ) y| ≤ 4 * max |Γ y| |deriv Γ y| := by
    intro y hy
    have heq : deriv (deriv Γ) y = -(R + y)⁻¹ * deriv Γ y +
        (((R + y)⁻¹) ^ 2 + 2 * φ y ^ 2) * Γ y := by nlinarith only [hΓeq y hy]
    rw [heq]
    exact magnetic_rhs_abs_le (hrec y hy).1 (hrec y hy).2 (hcap y hy).1 (hcap y hy).2
  have hgr := LinearIVP.pair_le_exp_of_second_order_bound hΓc hΓdc
    (fun y hy => ((hΓC y ⟨hy.1, hy.2.le⟩).differentiableAt (by norm_num)).hasDerivAt)
    (fun y hy => ((hΓd y ⟨hy.1, hy.2.le⟩).differentiableAt (by norm_num)).hasDerivAt)
    hinit (by norm_num : (1 : ℝ) ≤ 4) (fun y hy => hΓ2 y ⟨hy.1, hy.2.le⟩)
  have hGB : ∀ y ∈ Icc (-L) M, max |Γ y| |deriv Γ y| ≤ G := by
    intro y hy
    exact (hgr y hy).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hy.2])) hB.le)
  have hsub : Icc (-M - 1) M ⊆ Icc (-L) M := Icc_subset_Icc (by linarith only [hML]) le_rfl
  have hunit : Icc (-M - 1) ((-M - 1) + 1) ⊆ Icc (-L) M := by
    intro y hy
    constructor <;> linarith only [hy.1, hy.2, hML, hM]
  obtain ⟨z, hz, hsmall⟩ := exists_small_deriv_of_unit_range (hφc.mono hunit)
    (fun y hy => ((hφC y (hunit ⟨hy.1.le, hy.2.le⟩)).differentiableAt (by norm_num)).differentiableWithinAt)
    (hcap _ (by constructor <;> linarith only [hML, hM]))
    (hcap _ (by constructor <;> linarith only [hML, hM]))
  let F : ℝ → ℝ := fun y => Γ y ^ 2 * φ y + β * φ y * (φ y ^ 2 - 1)
  have hFc : ContinuousOn F (Icc (-M - 1) M) :=
    (((hΓc.pow 2).mul hφc).add ((continuousOn_const.mul hφc).mul
      ((hφc.pow 2).sub continuousOn_const))).mono hsub
  have hFb : ∀ y ∈ Icc (-M - 1) M, |F y| ≤ H := by
    intro y hy
    exact scalar_forcing_abs_le (hcap y (hsub hy)).1 (hcap y (hsub hy)).2 hβ0 hβ4 hG.le
      ((le_max_left _ _).trans (hGB y (hsub hy)))
  have hpd : ∀ y ∈ Icc (-M - 1) M, HasDerivAt (deriv φ) (F y - (R + y)⁻¹ * deriv φ y) y := by
    intro y hy
    apply ((hφd y (hsub hy)).differentiableAt (by norm_num)).hasDerivAt.congr_deriv
    dsimp only [F]
    linarith only [hφeq y (hsub hy)]
  have hPB := scalar_derivative_bound_from_point hM (by linarith only [hML, hRL]) hH.le
    ⟨hz.1.le, by linarith only [hz.2]⟩ hsmall hFc hpd hFb
  intro y hy
  have hyfull : y ∈ Icc (-L) M := ⟨by linarith only [hy.1, hML], hy.2⟩
  have hyinner : y ∈ Icc (-M - 1) M := ⟨by linarith only [hy.1], hy.2⟩
  have hφval : |φ y| ≤ 1 := by simpa only [abs_of_nonneg (hcap y hyfull).1] using (hcap y hyfull).2
  have hΓval : |Γ y| ≤ G := (le_max_left _ _).trans (hGB y hyfull)
  have hΓder : |deriv Γ y| ≤ G := (le_max_right _ _).trans (hGB y hyfull)
  have hφder : |deriv φ y| ≤ P := hPB y hy
  have hΓsec : |deriv (deriv Γ) y| ≤ 4 * G :=
    (hΓ2 y hyfull).trans (mul_le_mul_of_nonneg_left (hGB y hyfull) (by norm_num))
  have hφsec : |deriv (deriv φ) y| ≤ H + P := by
    have heq : deriv (deriv φ) y = F y - (R + y)⁻¹ * deriv φ y := by
      dsimp only [F]
      linarith only [hφeq y hyfull]
    rw [heq]
    apply (abs_sub _ _).trans
    apply add_le_add (hFb y hyinner)
    rw [abs_mul, abs_of_nonneg (hrec y hyfull).1]
    have hm : (R + y)⁻¹ * |deriv φ y| ≤ |deriv φ y| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (hrec y hyfull).2 (abs_nonneg (deriv φ y))
    exact hm.trans hφder
  dsimp only [C]
  exact ⟨by linarith only [hφval, hG, hP, hH],
    by linarith only [hΓval, hG, hP, hH],
    by linarith only [hφder, hG, hP, hH],
    by linarith only [hΓder, hG, hP, hH],
    by linarith only [hφsec, hG],
    by linarith only [hΓsec, hG, hP, hH]⟩

end GiantVortex.RadialCore
end
