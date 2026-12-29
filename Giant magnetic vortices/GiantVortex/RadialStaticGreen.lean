module

public import GiantVortex.ExteriorBesselGreenResponse
import GiantVortex.ModifiedBesselKRecurrences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order-zero Dirichlet Green comparison on a translated radial ray.
The two-mode terminal integral T has the opposite source sign. Subtracting T
from its boundary value times K₀(u)/K₀(R) gives the zero-boundary response. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialStatic
open ModifiedBessel

private theorem decaying_mode {q R : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hR : 1 ≤ R)
    (hqR : 1 ≤ q * R) :
    ∃ k k' : ℝ → ℝ, ∃ B : ℝ, 0 < B ∧ 0 < k 0 ∧
      ∀ x ∈ Ici (0 : ℝ), |k x| ≤ B * Real.exp (-q * x) ∧
        HasDerivWithinAt k (k' x) (Ici 0) x ∧
        HasDerivWithinAt k' (-1 / (R + x) * k' x + q^2 * k x) (Ici 0) x := by
  let Q : Ioi (0 : ℝ) := ⟨q, hq⟩
  let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
    Real.cosh t ^ (0 : ℕ) * Real.exp (-(q * z) * Real.cosh t)
  obtain ⟨B, hB, hmode⟩ := exists_uniform_normalized_mode_envelopes q hq
  have hr := zero_lt_one.trans_le hR
  refine ⟨fun x => f (R + x), fun x => deriv f (R + x), B, hB, ?_, ?_⟩
  · have hpos := K_pos 0 ⟨q * R, mul_pos hq hr⟩
    rw [K_zero_eq_integral] at hpos
    simpa only [f, pow_zero, one_mul, add_zero] using hpos
  intro x hx
  have he := translated_normalized_mode_derivatives Q 0 hr (le_refl 0) x hx
  refine ⟨?_, he.1, ?_⟩
  · have hRx : 1 ≤ R + x := hR.trans (le_add_of_nonneg_right hx)
    have harg := hqR.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) hq.le)
    have h := (hmode Q ⟨R + x, zero_lt_one.trans_le hRx⟩ le_rfl
      (show q ≤ 4 by linarith only [hq1]) harg).1
    have hs : 1 ≤ Real.sqrt (R + x) := Real.one_le_sqrt.mpr hRx
    have hm : Real.exp (-q * (R + x)) ≤ Real.exp (-q * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left hr.le)
        (neg_nonpos.mpr hq.le))
    simp only [f, pow_zero, one_mul]
    exact h.trans ((div_le_self (by positivity) hs).trans (mul_le_mul_of_nonneg_left hm hB.le))
  · simpa only [Fin.val_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, add_zero] using he.2.2.1

private theorem terminal_source {q R A : ℝ} {F : ℝ → ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hR : 1 ≤ R) (hqR : 1 ≤ q * R)
    (hA : 0 ≤ A) (hF : ContinuousOn F (Ici 0))
    (hsrc : ∀ t ∈ Ici (0 : ℝ), |F t| ≤ A * Real.exp (-(q + q) * t)) :
    ∃ w w' : ℝ → ℝ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ Ici (0 : ℝ), |w x| ≤ B * Real.exp (-q * x) ∧
        HasDerivWithinAt w (w' x) (Ici 0) x ∧
        HasDerivWithinAt w' (-1 / (R + x) * w' x + q^2 * w x + F x) (Ici 0) x := by
  let Q : Ioi (0 : ℝ) := ⟨q, hq⟩
  let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
    Real.cosh t ^ (0 : ℕ) * Real.exp (-(q * z) * Real.cosh t)
  let g₀ := fun z : ℝ => I 0 (q * z)
  let a := fun t => (R + t) * g₀ (R + t) * F t
  let b := fun t => (R + t) * f₀ (R + t) * F t
  let w := fun x => f₀ (R + x) * (∫ t in Ici x, a t) - g₀ (R + x) * (∫ t in Ici x, b t)
  let w' := fun x => deriv f₀ (R + x) * (∫ t in Ici x, a t) -
    deriv g₀ (R + x) * (∫ t in Ici x, b t)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_green_response_jet_bound q hq
  have hd := normalized_green_response_derivatives Q 0 hR (le_refl 0) hqR hq hA hF hsrc
  refine ⟨w, w', C * A, mul_nonneg hC.le hA, ?_⟩
  intro x hx
  refine ⟨?_, hd.1 x hx, ?_⟩
  · have h := hbound Q le_rfl (show q ≤ 4 by linarith only [hq1])
      R 0 A hR le_rfl hqR hA 0 F hF hsrc x hx
    have hxq : 1 ≤ Real.exp (q * x) := Real.one_le_exp_iff.mpr (mul_nonneg hq.le hx)
    exact (le_mul_of_one_le_left (abs_nonneg (w x)) hxq).trans
      ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_pos _).le).trans h)
  · simpa only [Fin.val_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, add_zero] using hd.2.1 x hx

/-- A homogeneous multiple plus the Dirichlet response, with prescribed
boundary value H. The source sign corresponds to −Δ + q². -/
theorem scalar_green_solution {q R A : ℝ} {F : ℝ → ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hR : 1 ≤ R) (hqR : 1 ≤ q * R)
    (hA : 0 ≤ A) (hF : ContinuousOn F (Ici 0))
    (hsrc : ∀ t ∈ Ici (0 : ℝ), |F t| ≤ A * Real.exp (-(q + q) * t)) (H : ℝ) :
    ∃ v v' : ℝ → ℝ, ∃ C : ℝ, 0 < C ∧ v 0 = H ∧
      ∀ x ∈ Ici (0 : ℝ), |v x| ≤ C * Real.exp (-q * x) ∧
        HasDerivWithinAt v (v' x) (Ici 0) x ∧
        HasDerivWithinAt v' (-1 / (R + x) * v' x + q^2 * v x - F x) (Ici 0) x := by
  obtain ⟨k, k', B, hB, hk0, hk⟩ := decaying_mode hq hq1 hR hqR
  obtain ⟨t, t', D, hD, ht⟩ := terminal_source hq hq1 hR hqR hA hF hsrc
  let a := (H + t 0) / k 0
  refine ⟨fun x => a * k x - t x, fun x => a * k' x - t' x, |a| * B + D + 1,
    by positivity, ?_, ?_⟩
  · dsimp only [a]
    rw [div_mul_cancel₀ _ hk0.ne', add_sub_cancel_right]
  intro x hx
  obtain ⟨bk, dk, ek⟩ := hk x hx
  obtain ⟨bt, dt, et⟩ := ht x hx
  refine ⟨?_, (dk.const_mul a).sub dt, ?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul, add_mul, mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left bk (abs_nonneg _)) bt).trans
      (le_add_of_nonneg_right (by positivity))
  · convert (ek.const_mul a).sub et using 1
    ring

end GiantVortex.RadialStatic
end
