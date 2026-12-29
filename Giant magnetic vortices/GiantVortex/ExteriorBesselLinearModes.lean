module

public import GiantVortex.ModifiedBesselKRecurrences
public import GiantVortex.ExteriorBesselScaledModes
public import GiantVortex.ForwardGreenWeightedJet
public import GiantVortex.HyperbolicLaplaceGaussianBounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Uniform jets of the literally renormalized homogeneous Bessel modes.
Local real integral representatives are used only at positive arguments. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

/-- The exact radial renormalization cancels the large exponential and square root. -/
theorem renormalized_envelope_bound {q R y D v : ℝ}
    (hq : 0 < q) (hR : 0 < R) (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hv : |v| ≤ D * Real.exp (-(q * (R + y))) / Real.sqrt (q * (R + y))) :
    Real.exp (q * y) * |Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) * v| ≤
      D * Real.sqrt (2 / Real.pi) := by
  have hu : 0 < q * (R + y) := mul_pos hq (add_pos_of_pos_of_nonneg hR hy)
  have hs : Real.sqrt (q * R) ≤ Real.sqrt (q * (R + y)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) hq.le)
  have hr : Real.sqrt (q * R) / Real.sqrt (q * (R + y)) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hu)).mpr hs
  have ha : Real.sqrt (2 * q * R / Real.pi) =
      Real.sqrt (2 / Real.pi) * Real.sqrt (q * R) := by
    rw [show 2 * q * R / Real.pi = (2 / Real.pi) * (q * R) by ring,
      Real.sqrt_mul (div_nonneg (by norm_num) Real.pi_pos.le)]
  have he : Real.exp (q * y) * Real.exp (q * R) * Real.exp (-(q * (R + y))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show q * y + q * R + -(q * (R + y)) = 0 by ring, Real.exp_zero]
  calc
    _ = (Real.sqrt (2 * q * R / Real.pi) *
        (Real.exp (q * y) * Real.exp (q * R))) * |v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.abs_exp]
      ring
    _ ≤ (Real.sqrt (2 * q * R / Real.pi) *
        (Real.exp (q * y) * Real.exp (q * R))) *
          (D * Real.exp (-(q * (R + y))) / Real.sqrt (q * (R + y))) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (D * Real.sqrt (2 / Real.pi)) *
        (Real.exp (q * y) * Real.exp (q * R) * Real.exp (-(q * (R + y)))) *
          (Real.sqrt (q * R) / Real.sqrt (q * (R + y))) := by rw [ha]; ring
    _ = (D * Real.sqrt (2 / Real.pi)) *
        (Real.sqrt (q * R) / Real.sqrt (q * (R + y))) := by rw [he, mul_one]
    _ ≤ D * Real.sqrt (2 / Real.pi) :=
      mul_le_of_le_one_right (mul_nonneg hD (Real.sqrt_nonneg _)) hr

/-- The four moments needed for the two C² jets share one fixed envelope. -/
theorem moment_bound_order_le_three {k : ℕ} (hk : k ≤ 3) {x : ℝ} (hx : 1 ≤ x) :
    |∫ t in Ioi (0 : ℝ), Real.cosh t ^ k * Real.exp (-x * Real.cosh t)| ≤
      (Real.exp 9 * Real.sqrt Real.pi) * Real.exp (-x) / Real.sqrt x := by
  obtain ⟨hn, hb⟩ := HyperbolicLaplace.integral_cosh_pow_exp_bounds k hx
  rw [abs_of_nonneg hn]
  have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have he : Real.exp ((k : ℝ) ^ 2) ≤ Real.exp 9 :=
    Real.exp_le_exp.mpr (by nlinarith only [hkR, Nat.cast_nonneg (α := ℝ) k])
  exact hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
    (Real.sqrt_nonneg _))

/-- Actual differentiation of a constant multiple of a shifted literal moment. -/
theorem hasDerivAt_scaled_translated_moment {q R y : ℝ}
    (hq : 0 < q) (hRy : 0 < R + y) (a : ℝ) (k : ℕ) :
    HasDerivAt (fun z : ℝ => a * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ k * Real.exp (-(q * (R + z)) * Real.cosh t))
      (-q * a * ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ (k + 1) * Real.exp (-(q * (R + y)) * Real.cosh t)) y := by
  have h := ((HyperbolicLaplace.hasDerivAt_moment (mul_pos hq hRy) k).comp y
    (((hasDerivAt_id y).const_add R).const_mul q)).const_mul a
  refine h.congr_deriv ?_
  simp only [mul_one]
  ring

/-- The second jet is the derivative of the actual first derivative. -/
theorem hasDerivAt_deriv_scaled_translated_moment {q R y : ℝ}
    (hq : 0 < q) (hRy : 0 < R + y) (a : ℝ) (k : ℕ) :
    HasDerivAt (deriv (fun z : ℝ => a * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ k * Real.exp (-(q * (R + z)) * Real.cosh t)))
      (q ^ 2 * a * ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ (k + 2) * Real.exp (-(q * (R + y)) * Real.cosh t)) y := by
  have hy : -R < y := by linarith only [hRy]
  have heq :
      deriv (fun z : ℝ => a * ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ k * Real.exp (-(q * (R + z)) * Real.cosh t)) =ᶠ[𝓝 y]
      (fun z : ℝ => -q * a * ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ (k + 1) * Real.exp (-(q * (R + z)) * Real.cosh t)) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact (hasDerivAt_scaled_translated_moment hq (by linarith only [show -R < z from hz]) a k).deriv
  have h := hasDerivAt_scaled_translated_moment hq hRy (-q * a) (k + 1)
  exact (h.congr_deriv (by ring)).congr_of_eventuallyEq heq

/-- The literal local representative equals the exact positive-domain K mode. -/
theorem renormalized_K_eq_moment (q : Ioi (0 : ℝ)) (R y : ℝ)
    (hRy : 0 < R + y) (ν : Fin 2) :
    Real.sqrt (2 * (q : ℝ) * R / Real.pi) * Real.exp ((q : ℝ) * R) *
      K (ν.val : ℝ) ⟨(q : ℝ) * (R + y), mul_pos q.property hRy⟩ =
    Real.sqrt (2 * (q : ℝ) * R / Real.pi) * Real.exp ((q : ℝ) * R) *
      ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val *
        Real.exp (-((q : ℝ) * (R + y)) * Real.cosh t) := by
  fin_cases ν
  · simp only [Nat.cast_zero, K_zero_eq_integral, pow_zero, one_mul]
  · simp only [Nat.cast_one, K_one_eq_integral, pow_one]

private theorem translated_scaled_second_ode {f : ℝ → ℝ} {a R y p Q : ℝ}
    (hd : HasDerivAt (deriv f) (p * deriv f (R + y) + Q * f (R + y)) (R + y)) :
    HasDerivAt (deriv (fun z : ℝ => a * f (R + z)))
      (p * deriv (fun z : ℝ => a * f (R + z)) y + Q * (a * f (R + y))) y := by
  have heq : deriv (fun z : ℝ => a * f (R + z)) =
      (fun z : ℝ => a * deriv f (R + z)) := by
    funext z
    rw [deriv_const_mul_field, deriv_comp_const_add]
  rw [heq]
  exact ((hd.comp_const_add R y).const_mul a).congr_deriv (by ring)

/-- The actual second derivative is obtained from the normalized homogeneous ODE. -/
theorem renormalized_mode_second_ode (q : Ioi (0 : ℝ)) (R y : ℝ)
    (hRy : 0 < R + y) (ν : Fin 2) :
    let A := Real.sqrt (2 * (q : ℝ) * R / Real.pi) * Real.exp ((q : ℝ) * R)
    let f : ℝ → ℝ := fun z => A * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
    HasDerivAt (deriv f) ((-1 / (R + y)) * deriv f y +
      ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + y) ^ 2) * f y) y := by
  intro A f
  let g : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
    Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
  have hd : HasDerivAt (deriv g) ((-1 / (R + y)) * deriv g (R + y) +
      ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + y) ^ 2) * g (R + y)) (R + y) := by
    fin_cases ν
    · simpa only [g, Nat.cast_zero, pow_zero, one_mul, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, add_zero] using hasDerivAt_deriv_scaled_k0 q ⟨R + y, hRy⟩
    · simpa only [g, Nat.cast_one, pow_one, one_pow] using
        hasDerivAt_deriv_normalized_k1 q ⟨R + y, hRy⟩
  exact translated_scaled_second_ode (a := A) hd

/-- Continuity of the actual second derivative extends through the closed cutoff. -/
theorem continuousOn_deriv_deriv_scaled_translated_moment {q R Y : ℝ}
    (hq : 0 < q) (hRY : 0 < R + Y) (a : ℝ) (k : ℕ) :
    ContinuousOn (deriv (deriv (fun z : ℝ => a * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ k * Real.exp (-(q * (R + z)) * Real.cosh t)))) (Ici Y) := by
  have hc : ContinuousOn (fun z : ℝ => q ^ 2 * a * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ (k + 2) * Real.exp (-(q * (R + z)) * Real.cosh t)) (Ici Y) := by
    intro z hz
    exact (hasDerivAt_scaled_translated_moment hq
      (by linarith only [hRY, show Y ≤ z from hz]) (q ^ 2 * a) (k + 2)).continuousAt.continuousWithinAt
  apply hc.congr
  intro z hz
  exact (hasDerivAt_deriv_scaled_translated_moment hq
    (by linarith only [hRY, show Y ≤ z from hz]) a k).deriv

/-- The first two jet bounds retain the exact renormalization. -/
theorem renormalized_mode_first_bounds (q : Ioi (0 : ℝ)) (hq4 : (q : ℝ) ≤ 4)
    (R y : ℝ) (hR : 0 < R) (hy : 0 ≤ y) (hqR : 1 ≤ (q : ℝ) * R) (ν : Fin 2) :
    let A := Real.sqrt (2 * (q : ℝ) * R / Real.pi) * Real.exp ((q : ℝ) * R)
    let f : ℝ → ℝ := fun z => A * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
    let B := (Real.exp 9 * Real.sqrt Real.pi) * Real.sqrt (2 / Real.pi)
    Real.exp ((q : ℝ) * y) * |f y| ≤ B ∧
      Real.exp ((q : ℝ) * y) * |deriv f y| ≤ 4 * B := by
  intro A f B
  have hRy : 0 < R + y := add_pos_of_pos_of_nonneg hR hy
  have hx : 1 ≤ (q : ℝ) * (R + y) :=
    hqR.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) q.property.le)
  have hD : 0 ≤ Real.exp 9 * Real.sqrt Real.pi :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hD (Real.sqrt_nonneg _)
  have hb (k : ℕ) (hk : k ≤ 3) :
      Real.exp ((q : ℝ) * y) * |A * ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ k * Real.exp (-((q : ℝ) * (R + y)) * Real.cosh t)| ≤ B :=
    renormalized_envelope_bound q.property hR hy hD (moment_bound_order_le_three hk hx)
  have hν : ν.val ≤ 1 := Nat.le_of_lt_succ ν.isLt
  refine ⟨hb ν.val (hν.trans (by norm_num)), ?_⟩
  have hs (v : ℝ) : Real.exp ((q : ℝ) * y) * |-(q : ℝ) * A * v| =
      (q : ℝ) * (Real.exp ((q : ℝ) * y) * |A * v|) := by
    rw [show -(q : ℝ) * A * v = -(q : ℝ) * (A * v) by ring,
      abs_mul, abs_neg, abs_of_pos q.property]
    ring
  rw [(hasDerivAt_scaled_translated_moment q.property hRy A ν.val).deriv, hs]
  exact (mul_le_mul_of_nonneg_left
    (hb (ν.val + 1) ((Nat.add_le_add_right hν 1).trans (by norm_num))) q.property.le).trans
    (mul_le_mul_of_nonneg_right hq4 hB)

/-- The final second-jet bound uses the homogeneous radial equation. -/
theorem renormalized_mode_jet_bound (q : Ioi (0 : ℝ)) (hq4 : (q : ℝ) ≤ 4)
    (R y : ℝ) (hR : 1 ≤ R) (hy : 0 ≤ y) (hqR : 1 ≤ (q : ℝ) * R) (ν : Fin 2) :
    let A := Real.sqrt (2 * (q : ℝ) * R / Real.pi) * Real.exp ((q : ℝ) * R)
    let f : ℝ → ℝ := fun z => A * ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
    let B := (Real.exp 9 * Real.sqrt Real.pi) * Real.sqrt (2 / Real.pi)
    Real.exp ((q : ℝ) * y) * (|f y| + |deriv f y| + |deriv (deriv f) y|) ≤ 80 * B := by
  intro A f B
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hRy : 0 < R + y := add_pos_of_pos_of_nonneg hR0 hy
  have hu : 1 ≤ R + y := hR.trans (le_add_of_nonneg_right hy)
  obtain ⟨hf, hdf⟩ := renormalized_mode_first_bounds q hq4 R y hR0 hy hqR ν
  have hB : 0 < B := mul_pos
    (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos))
  have hf4 : Real.exp ((q : ℝ) * y) * |f y| ≤ 4 * B :=
    hf.trans (by linarith only [hB])
  have hP : |-1 / (R + y)| ≤ (1 : ℝ) := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hRy]
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hu
  have hν : (ν.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ν.isLt
  have hν2 : (ν.val : ℝ) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (Nat.cast_nonneg ν.val) hν 2
  have hu2 : 1 ≤ (R + y) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu 2
  have hq2 : (q : ℝ) ^ 2 ≤ 16 := by
    calc
      _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ q.property.le hq4 2
      _ = 16 := by norm_num
  have hfrac : (ν.val : ℝ) ^ 2 / (R + y) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hRy)).mpr (hν2.trans hu2)
  have hQ : |(q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + y) ^ 2| ≤ 17 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hq2, hfrac]
  have hh := ForwardTailGreen.weighted_inhomogeneous_jet_bound
    (σ := Real.exp ((q : ℝ) * y)) (P := -1 / (R + y))
    (Q := (q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + y) ^ 2)
    (u := f y) (v := deriv f y) (F := 0) (p := 1) (q := 17) (B := 4 * B) (D := 0)
    (Real.exp_pos _).le hP hQ hf4 hdf (by simp)
  rw [(renormalized_mode_second_ode q R y hRy ν).deriv]
  simp only [add_zero] at hh
  nlinarith only [hh]

/-- One constant controls the actual C² jets before the rate, radius and cutoff. -/
theorem exists_uniform_renormalized_decaying_jets :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ioi (0 : ℝ), (q : ℝ) ≤ 4 →
      ∀ R : ℝ, 1 ≤ R → 1 ≤ (q : ℝ) * R → ∀ Y : ℝ, 0 ≤ Y → ∀ ν : Fin 2,
      let A := Real.sqrt (2 * (q : ℝ) * R / Real.pi) * Real.exp ((q : ℝ) * R)
      let f : ℝ → ℝ := fun z => A * ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
      ContinuousOn (deriv (deriv f)) (Ici Y) ∧
      ∀ y : ℝ, Y ≤ y → HasDerivAt f (deriv f y) y ∧
        HasDerivAt (deriv f) (deriv (deriv f) y) y ∧
        Real.exp ((q : ℝ) * y) * (|f y| + |deriv f y| + |deriv (deriv f) y|) ≤ C := by
  let B := (Real.exp 9 * Real.sqrt Real.pi) * Real.sqrt (2 / Real.pi)
  have hB : 0 < B := mul_pos
    (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos))
  refine ⟨80 * B, mul_pos (by norm_num) hB, ?_⟩
  intro q hq4 R hR hqR Y hY ν A f
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  refine ⟨continuousOn_deriv_deriv_scaled_translated_moment q.property
    (add_pos_of_pos_of_nonneg hR0 hY) A ν.val, ?_⟩
  intro y hy
  have hy0 : 0 ≤ y := hY.trans hy
  have hRy : 0 < R + y := add_pos_of_pos_of_nonneg hR0 hy0
  exact ⟨(hasDerivAt_scaled_translated_moment q.property hRy A ν.val).differentiableAt.hasDerivAt,
    (renormalized_mode_second_ode q R y hRy ν).differentiableAt.hasDerivAt,
    renormalized_mode_jet_bound q hq4 R y hR hy0 hqR ν⟩

end GiantVortex.ModifiedBessel
end
