module

public import GiantVortex.ForwardTailGreenCalculus
public import GiantVortex.WeightedKernelTail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Generic integral identities and weighted estimates for two-mode Green responses. -/

public section
open Set MeasureTheory
namespace GiantVortex.ForwardTailGreen

/-- Separate integrable mode tails give the literal forward Green integral. -/
theorem linear_tail_as_integral {Y x α δ : ℝ} {f g a b F w : ℝ → ℝ}
    (hia : IntegrableOn a (Ici Y)) (hib : IntegrableOn b (Ici Y))
    (haF : ∀ s ∈ Ici Y, a s = g s * F s / w s)
    (hbF : ∀ s ∈ Ici Y, b s = f s * F s / w s) (hx : Y ≤ x) :
    IntegrableOn (fun s => ((α * g s - δ * f s) / w s) * F s) (Ici x) ∧
      α * (∫ s in Ici x, a s) - δ * (∫ s in Ici x, b s) =
        ∫ s in Ici x, ((α * g s - δ * f s) / w s) * F s := by
  have hiax := (hia.mono_set (Ici_subset_Ici.mpr hx)).const_mul (α)
  have hibx := (hib.mono_set (Ici_subset_Ici.mpr hx)).const_mul (δ)
  have hform : ∀ s ∈ Ici x, α * a s - δ * b s =
      ((α * g s - δ * f s) / w s) * F s := by
    intro s hs
    rw [haF s (hx.trans hs), hbF s (hx.trans hs)]
    ring
  refine ⟨IntegrableOn.congr_fun (hiax.sub hibx) hform measurableSet_Ici, ?_⟩
  calc
    α * (∫ s in Ici x, a s) - δ * (∫ s in Ici x, b s) =
        ∫ s in Ici x, (α * a s - δ * b s) := by
      rw [integral_sub hiax hibx, integral_const_mul, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
      exact hform s hs

/-- A kernel envelope bounds any fixed linear combination of the two mode tails. -/
theorem linear_tail_weighted_bound {Y x α δ q c C D : ℝ} {f g a b F w : ℝ → ℝ}
    (hc : 0 < c) (hx₀ : 0 ≤ x) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hia : IntegrableOn a (Ici Y)) (hib : IntegrableOn b (Ici Y))
    (haF : ∀ s ∈ Ici Y, a s = g s * F s / w s)
    (hbF : ∀ s ∈ Ici Y, b s = f s * F s / w s) (hx : Y ≤ x)
    (hK : ContinuousOn (fun s => (α * g s - δ * f s) / w s) (Ici x))
    (hF : ContinuousOn F (Ici Y))
    (hKb : ∀ s ∈ Ici x, |(α * g s - δ * f s) / w s| ≤
      C * (1 + s - x) * Real.exp (q * (s - x)))
    (hFb : ∀ s ∈ Ici Y, |F s| ≤ D * Real.exp (-(q + c) * s)) :
    Real.exp (q * x) * |α * (∫ s in Ici x, a s) - δ * (∫ s in Ici x, b s)| ≤
      C * D * (1 / c + 1 / c ^ 2) * Real.exp (-c * x) := by
  rw [(linear_tail_as_integral hia hib haF hbF hx).2]
  exact (weighted_forward_kernel_tail hc hx₀ hC hD hK
    (hF.mono (Ici_subset_Ici.mpr hx)) hKb
      (fun s hs => hFb s (hx.trans hs))).2

/-- Actual mode equations construct two adjacent response derivatives, including
the cutoff; continuity of the second jet follows from the inhomogeneous equation. -/
theorem response_derivative_chain {Y : ℝ} {f fp g gp a b P Q F w : ℝ → ℝ}
    (hf : ∀ x ∈ Ici Y, HasDerivWithinAt f (fp x) (Ici Y) x)
    (hg : ∀ x ∈ Ici Y, HasDerivWithinAt g (gp x) (Ici Y) x)
    (hfp : ∀ x ∈ Ici Y,
      HasDerivWithinAt fp (P x * fp x + Q x * f x) (Ici Y) x)
    (hgp : ∀ x ∈ Ici Y,
      HasDerivWithinAt gp (P x * gp x + Q x * g x) (Ici Y) x)
    (ha : ContinuousOn a (Ici Y)) (hb : ContinuousOn b (Ici Y))
    (hia : IntegrableOn a (Ici Y)) (hib : IntegrableOn b (Ici Y))
    (haF : ∀ x ∈ Ici Y, a x = g x * F x / w x)
    (hbF : ∀ x ∈ Ici Y, b x = f x * F x / w x)
    (hW : ∀ x ∈ Ici Y, f x * gp x - fp x * g x = w x)
    (hw : ∀ x ∈ Ici Y, w x ≠ 0)
    (hP : ContinuousOn P (Ici Y)) (hQ : ContinuousOn Q (Ici Y))
    (hF : ContinuousOn F (Ici Y)) :
    let U₀ : ℝ → ℝ := fun x =>
      f x * (∫ s in Ici x, a s) - g x * (∫ s in Ici x, b s)
    let U₁ : ℝ → ℝ := fun x =>
      fp x * (∫ s in Ici x, a s) - gp x * (∫ s in Ici x, b s)
    let U₂ : ℝ → ℝ := fun x => P x * U₁ x + Q x * U₀ x + F x
    (∀ x ∈ Ici Y, HasDerivWithinAt U₀ (U₁ x) (Ici Y) x) ∧
      (∀ x ∈ Ici Y, HasDerivWithinAt U₁ (U₂ x) (Ici Y) x) ∧
      ContinuousOn U₂ (Ici Y) := by
  dsimp only
  have h₀ : ∀ x ∈ Ici Y,
      HasDerivWithinAt
        (fun y => f y * (∫ s in Ici y, a s) - g y * (∫ s in Ici y, b s))
        (fp x * (∫ s in Ici x, a s) - gp x * (∫ s in Ici x, b s)) (Ici Y) x := by
    intro x hx
    apply hasDerivWithinAt_response (hf x hx) (hg x hx) ha hb hia hib _ hx
    rw [haF x hx, hbF x hx]
    ring
  have h₁ : ∀ x ∈ Ici Y,
      HasDerivWithinAt
        (fun y => fp y * (∫ s in Ici y, a s) - gp y * (∫ s in Ici y, b s))
        (P x * (fp x * (∫ s in Ici x, a s) - gp x * (∫ s in Ici x, b s)) +
          Q x * (f x * (∫ s in Ici x, a s) - g x * (∫ s in Ici x, b s)) + F x)
        (Ici Y) x := fun x hx =>
    hasDerivWithinAt_responseJet_of_ode (hfp x hx) (hgp x hx) ha hb hia hib
      (haF x hx) (hbF x hx) (hW x hx) (hw x hx) hx
  exact ⟨h₀, h₁, ((hP.mul (fun x hx => (h₁ x hx).continuousWithinAt)).add
    (hQ.mul (fun x hx => (h₀ x hx).continuousWithinAt))).add hF⟩

/-- The inhomogeneous equation controls the second jet after the first two bounds. -/
theorem inhomogeneous_jet_bound {P Q u v F p q B D : ℝ}
    (hP : |P| ≤ p) (hQ : |Q| ≤ q) (hu : |u| ≤ B) (hv : |v| ≤ B)
    (hF : |F| ≤ D) :
    |u| + |v| + |P * v + Q * u + F| ≤ (2 + p + q) * B + D := by
  have hPv : |P * v| ≤ p * B := by
    rw [abs_mul]
    exact mul_le_mul hP hv (abs_nonneg _) ((abs_nonneg _).trans hP)
  have hQu : |Q * u| ≤ q * B := by
    rw [abs_mul]
    exact mul_le_mul hQ hu (abs_nonneg _) ((abs_nonneg _).trans hQ)
  have hsecond : |P * v + Q * u + F| ≤ p * B + q * B + D :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hPv hQu)) hF)
  nlinarith only [hu, hv, hsecond]

/-- Multiplication by a nonnegative weight preserves the equation-based jet bound. -/
theorem weighted_inhomogeneous_jet_bound {σ P Q u v F p q B D : ℝ}
    (hσ : 0 ≤ σ) (hP : |P| ≤ p) (hQ : |Q| ≤ q)
    (hu : σ * |u| ≤ B) (hv : σ * |v| ≤ B) (hF : σ * |F| ≤ D) :
    σ * (|u| + |v| + |P * v + Q * u + F|) ≤ (2 + p + q) * B + D := by
  have hau : |σ * u| ≤ B := by rwa [abs_mul, abs_of_nonneg hσ]
  have hav : |σ * v| ≤ B := by rwa [abs_mul, abs_of_nonneg hσ]
  have haF : |σ * F| ≤ D := by rwa [abs_mul, abs_of_nonneg hσ]
  have h := inhomogeneous_jet_bound hP hQ hau hav haF
  have heq : P * (σ * v) + Q * (σ * u) + σ * F =
      σ * (P * v + Q * u + F) := by ring
  rw [heq, abs_mul, abs_mul, abs_mul, abs_of_nonneg hσ] at h
  simpa only [mul_add] using h

end GiantVortex.ForwardTailGreen
end
