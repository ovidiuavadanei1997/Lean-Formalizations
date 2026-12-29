module

public import GiantVortex.CHMOIVP
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite CHMO state bounds inside the scalar strip

The estimates apply to an actual state curve on a finite interval, with only
continuity and right derivatives on the interval. The gauge pair is bounded
by a linear Grönwall estimate, which then bounds the scalar acceleration.
No global existence or persistence of the scalar strip is asserted.
-/

public section

open Set

namespace GiantVortex.CHMOStrip

/-- Initial supremum norm of the two gauge coordinates. -/
@[expose] noncomputable def gaugeInitialBound (z : Fin 4 → ℝ) : ℝ := max |z 2| |z 3|

/-- Explicit scalar acceleration bound over an interval of duration `T`. -/
@[expose] noncomputable def stripAccelerationBound (κ T : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  κ ^ 2 * (1 + (gaugeInitialBound z * Real.exp T) ^ 2)

/-- A common finite bound for all four coordinates, using only the initial
state and interval duration. The absolute duration makes it nonnegative for
every real argument, including empty intervals. -/
@[expose] noncomputable def stripStateBound (κ T : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  1 + |z 1| + stripAccelerationBound κ T z * |T| + gaugeInitialBound z * Real.exp T

theorem gaugeInitialBound_nonneg (z : Fin 4 → ℝ) : 0 ≤ gaugeInitialBound z :=
  (abs_nonneg (z 2)).trans (le_max_left _ _)

theorem stripAccelerationBound_nonneg (κ T : ℝ) (z : Fin 4 → ℝ) :
    0 ≤ stripAccelerationBound κ T z := by
  unfold stripAccelerationBound
  positivity

theorem stripStateBound_nonneg (κ T : ℝ) (z : Fin 4 → ℝ) : 0 ≤ stripStateBound κ T z := by
  have hB := gaugeInitialBound_nonneg z
  have hQ := stripAccelerationBound_nonneg κ T z
  unfold stripStateBound
  positivity

/-- The two gauge coordinates obey a genuine exponential bound while the
scalar coordinate remains in the unit strip. -/
theorem gauge_pair_bound_on_strip (κ a b : ℝ) (Y : ℝ → (Fin 4 → ℝ))
    (hY : ContinuousOn Y (Icc a b))
    (hYd : ∀ t ∈ Ico a b,
      HasDerivWithinAt Y (CHMOIVP.vectorField κ (Y t)) (Ici t) t)
    (hstrip : ∀ t ∈ Icc a b, |Y t 0| ≤ 1) :
    ∀ t ∈ Icc a b,
      max |Y t 2| |Y t 3| ≤ gaugeInitialBound (Y a) * Real.exp (t - a) := by
  have hpair : ContinuousOn (fun t => (Y t 2, Y t 3)) (Icc a b) :=
    ((continuous_apply 2).comp_continuousOn hY).prodMk
      ((continuous_apply 3).comp_continuousOn hY)
  have hpaird : ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun t => (Y t 2, Y t 3))
        (Y t 3, Y t 0 ^ 2 * Y t 2) (Ici t) t := by
    intro t ht
    have h₂ := (hasDerivWithinAt_pi.mp (hYd t ht)) 2
    have h₃ := (hasDerivWithinAt_pi.mp (hYd t ht)) 3
    change HasDerivWithinAt (fun s => Y s 2) (Y t 3) (Ici t) t at h₂
    change HasDerivWithinAt (fun s => Y s 3) (Y t 0 ^ 2 * Y t 2) (Ici t) t at h₃
    exact h₂.prodMk h₃
  have hnorm : ∀ t ∈ Ico a b,
      ‖(Y t 3, Y t 0 ^ 2 * Y t 2)‖ ≤ 1 * ‖(Y t 2, Y t 3)‖ + 0 := by
    intro t ht
    have hψ : ‖Y t 0‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs] using hstrip t ⟨ht.1, ht.2.le⟩
    have hψsq : ‖Y t 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hψ
    simp only [Prod.norm_def, one_mul, add_zero]
    refine max_le (le_max_right _ _) ?_
    calc
      ‖Y t 0 ^ 2 * Y t 2‖ = ‖Y t 0‖ ^ 2 * ‖Y t 2‖ := by rw [norm_mul, norm_pow]
      _ ≤ 1 * ‖Y t 2‖ := mul_le_mul_of_nonneg_right hψsq (norm_nonneg _)
      _ ≤ max ‖Y t 2‖ ‖Y t 3‖ := by rw [one_mul]; exact le_max_left _ _
  have hinit : ‖(Y a 2, Y a 3)‖ ≤ gaugeInitialBound (Y a) := by
    simp only [Prod.norm_def, Real.norm_eq_abs, gaugeInitialBound, le_refl]
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hpair hpaird hinit hnorm
  intro t ht
  simpa only [Prod.norm_def, Real.norm_eq_abs, gronwallBound_ε0, one_mul] using hG t ht

private theorem scalar_field_bound (κ L : ℝ) (z : Fin 4 → ℝ)
    (hψ : |z 0| ≤ 1) (hA : |z 2| ≤ L) :
    |CHMOIVP.vectorField κ z 1| ≤ κ ^ 2 * (1 + L ^ 2) := by
  have hψsq : z 0 ^ 2 ≤ 1 := by
    simpa only [sq_abs] using (pow_le_one₀ (abs_nonneg (z 0)) hψ : |z 0| ^ 2 ≤ 1)
  have hψterm : |z 0 ^ 2 - 1| ≤ 1 := by
    rw [abs_of_nonpos (by linarith only [hψsq])]
    linarith only [sq_nonneg (z 0)]
  have hAsq : |z 2 ^ 2| ≤ L ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hterm : |z 0 ^ 2 - 1 + z 2 ^ 2| ≤ 1 + L ^ 2 :=
    (abs_add_le _ _).trans (add_le_add hψterm hAsq)
  change |κ ^ 2 * z 0 * (z 0 ^ 2 - 1 + z 2 ^ 2)| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg κ)]
  exact mul_le_mul (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hψ (sq_nonneg κ)) hterm (abs_nonneg _) (sq_nonneg κ)

/-- The actual scalar velocity has a finite linear bound obtained from the
proved gauge estimate, with no supplied velocity or gauge bound premise. -/
theorem scalar_velocity_bound_on_strip (κ a b : ℝ) (Y : ℝ → (Fin 4 → ℝ))
    (hY : ContinuousOn Y (Icc a b))
    (hYd : ∀ t ∈ Ico a b,
      HasDerivWithinAt Y (CHMOIVP.vectorField κ (Y t)) (Ici t) t)
    (hstrip : ∀ t ∈ Icc a b, |Y t 0| ≤ 1) :
    ∀ t ∈ Icc a b,
      |Y t 1| ≤ |Y a 1| + stripAccelerationBound κ (b - a) (Y a) * (t - a) := by
  have hpair := gauge_pair_bound_on_strip κ a b Y hY hYd hstrip
  have hscalar : ContinuousOn (fun t => Y t 1) (Icc a b) :=
    (continuous_apply 1).comp_continuousOn hY
  have hscalard : ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun s => Y s 1) (CHMOIVP.vectorField κ (Y t) 1) (Ici t) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (hYd t ht)) 1
  have hacc : ∀ t ∈ Ico a b,
      ‖CHMOIVP.vectorField κ (Y t) 1‖ ≤
        0 * ‖Y t 1‖ + stripAccelerationBound κ (b - a) (Y a) := by
    intro t ht
    have hA : |Y t 2| ≤ gaugeInitialBound (Y a) * Real.exp (b - a) :=
      ((le_max_left _ _).trans (hpair t ⟨ht.1, ht.2.le⟩)).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (sub_le_sub_right ht.2.le a)) (gaugeInitialBound_nonneg _))
    simpa only [Real.norm_eq_abs, zero_mul, zero_add, stripAccelerationBound] using
      scalar_field_bound κ (gaugeInitialBound (Y a) * Real.exp (b - a)) (Y t)
        (hstrip t ⟨ht.1, ht.2.le⟩) hA
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hscalar hscalard
    (δ := |Y a 1|) (by simp only [Real.norm_eq_abs, le_refl]) hacc
  intro t ht
  simpa only [Real.norm_eq_abs, gronwallBound_K0] using hG t ht

/-- A finite state bound for every supplied CHMO trajectory on a finite
interval while its scalar coordinate stays in the unit strip. No equation
or regularity is required outside that interval. -/
theorem state_bound_on_strip (κ a b : ℝ) (Y : ℝ → (Fin 4 → ℝ))
    (hY : ContinuousOn Y (Icc a b))
    (hYd : ∀ t ∈ Ico a b,
      HasDerivWithinAt Y (CHMOIVP.vectorField κ (Y t)) (Ici t) t)
    (hstrip : ∀ t ∈ Icc a b, |Y t 0| ≤ 1) :
    ∀ t ∈ Icc a b, ‖Y t‖ ≤ stripStateBound κ (b - a) (Y a) := by
  have hpair := gauge_pair_bound_on_strip κ a b Y hY hYd hstrip
  have hscalar := scalar_velocity_bound_on_strip κ a b Y hY hYd hstrip
  have hB : 0 ≤ gaugeInitialBound (Y a) * Real.exp (b - a) :=
    mul_nonneg (gaugeInitialBound_nonneg _) (Real.exp_pos _).le
  have hQ : 0 ≤ stripAccelerationBound κ (b - a) (Y a) :=
    stripAccelerationBound_nonneg _ _ _
  have hQT : 0 ≤ stripAccelerationBound κ (b - a) (Y a) * |b - a| :=
    mul_nonneg hQ (abs_nonneg _)
  have hC₀ : 1 ≤ stripStateBound κ (b - a) (Y a) := by
    unfold stripStateBound
    linarith only [abs_nonneg (Y a 1), hQT, hB]
  have hC₁ : |Y a 1| + stripAccelerationBound κ (b - a) (Y a) * |b - a| ≤
      stripStateBound κ (b - a) (Y a) := by
    unfold stripStateBound
    linarith only [hB]
  have hC₂ : gaugeInitialBound (Y a) * Real.exp (b - a) ≤
      stripStateBound κ (b - a) (Y a) := by
    unfold stripStateBound
    linarith only [abs_nonneg (Y a 1), hQT]
  intro t ht
  have hpair' : max |Y t 2| |Y t 3| ≤ gaugeInitialBound (Y a) * Real.exp (b - a) :=
    (hpair t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_sub_right ht.2 a)) (gaugeInitialBound_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (stripStateBound_nonneg _ _ _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (hstrip t ht).trans hC₀
  · exact (hscalar t ht).trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left
        ((sub_le_sub_right ht.2 a).trans (le_abs_self _)) hQ)).trans hC₁)
  · exact ((le_max_left _ _).trans hpair').trans hC₂
  · exact ((le_max_right _ _).trans hpair').trans hC₂

end GiantVortex.CHMOStrip

end
