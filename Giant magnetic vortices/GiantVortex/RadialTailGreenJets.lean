module

public import GiantVortex.ExteriorBesselGreenResponse
import Mathlib.Tactic.Ring

/-! Literal radial exterior Green response and its differentiated row,
including the endpoint of the closed ray. -/

public section
open Set MeasureTheory
namespace GiantVortex.ForwardTailGreen

/-- Differentiating the two-mode response gives the first kernel jet
integrated against the same source. The second derivative uses the radial
equation with the Wronskian boundary term. -/
theorem radial_response_jets {q K R c M : ℝ} (ν : Fin 2) {F : ℝ → ℝ}
    (hq : 0 < q) (hK : 1 ≤ K) (hR : 1 ≤ R) (hqR : 1 ≤ q * R)
    (hc : 0 < c) (hM : 0 ≤ M) (hF : ContinuousOn F (Ici K))
    (hFb : ∀ s ∈ Ici K, |F s| ≤ M * Real.exp (-(q + c) * s)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => ModifiedBessel.I ν.val (q * z)
    let G : ℝ → ℝ → ℝ := fun y s =>
      (R + s) * (f (R + y) * g (R + s) - g (R + y) * f (R + s))
    let D : ℝ → ℝ → ℝ := fun y s =>
      (R + s) * (deriv f (R + y) * g (R + s) - deriv g (R + y) * f (R + s))
    let w : ℝ → ℝ := fun y => ∫ s in Ici y, G y s * F s
    let w1 : ℝ → ℝ := fun y => ∫ s in Ici y, D y s * F s
    ∀ y ∈ Ici K,
      IntegrableOn (fun s => G y s * F s) (Ici y) ∧
      IntegrableOn (fun s => D y s * F s) (Ici y) ∧
      HasDerivWithinAt w (w1 y) (Ici K) y ∧
      HasDerivWithinAt w1
        (-1 / (R + y) * w1 y + (q ^ 2 + (ν.val : ℝ) ^ 2 / (R + y) ^ 2) * w y + F y)
        (Ici K) y := by
  intro f g G D w w1
  let a : ℝ → ℝ := fun s => (R + s) * g (R + s) * F s
  let b : ℝ → ℝ := fun s => (R + s) * f (R + s) * F s
  let U₀ : ℝ → ℝ := fun y =>
    f (R + y) * (∫ s in Ici y, a s) - g (R + y) * (∫ s in Ici y, b s)
  let U₁ : ℝ → ℝ := fun y =>
    deriv f (R + y) * (∫ s in Ici y, a s) - deriv g (R + y) * (∫ s in Ici y, b s)
  have hK₀ := zero_le_one.trans hK
  have h₀ : ∀ y ∈ Ici K, IntegrableOn (fun s => G y s * F s) (Ici y) ∧ U₀ y = w y :=
    ModifiedBessel.normalized_green_response_integral ⟨q, hq⟩ ν hR hK₀ hqR hc hM hF hFb
  have h₁ : ∀ y ∈ Ici K, IntegrableOn (fun s => D y s * F s) (Ici y) ∧ U₁ y = w1 y := by
    obtain ⟨hib, hia⟩ : IntegrableOn b (Ici K) ∧ IntegrableOn a (Ici K) :=
      ModifiedBessel.normalized_mode_tails_integrable ⟨q, hq⟩ ν hR hK₀ hqR hc hM hF hFb
    have ha : ∀ s ∈ Ici K, a s = g (R + s) * F s / (1 / (R + s)) := by
      intro s _
      dsimp only [a]
      rw [one_div, div_inv_eq_mul]
      ring
    have hb : ∀ s ∈ Ici K, b s = f (R + s) * F s / (1 / (R + s)) := by
      intro s _
      dsimp only [b]
      rw [one_div, div_inv_eq_mul]
      ring
    intro y hy
    have hi := linear_tail_as_integral
      (f := fun s => f (R + s)) (g := fun s => g (R + s))
      (w := fun s => 1 / (R + s)) (F := F)
      (α := deriv f (R + y)) (δ := deriv g (R + y)) hia hib ha hb hy
    have he : (fun s => ((deriv f (R + y) * g (R + s) -
        deriv g (R + y) * f (R + s)) / (1 / (R + s))) * F s) = (fun s => D y s * F s) := by
      funext s
      dsimp only [D]
      rw [one_div, div_inv_eq_mul, mul_comm _ (R + s)]
    rw [he] at hi
    exact hi
  have hd := ModifiedBessel.normalized_green_response_derivatives
    ⟨q, hq⟩ ν hR hK₀ hqR hc hM hF hFb
  intro y hy
  refine ⟨(h₀ y hy).1, (h₁ y hy).1, ?_, ?_⟩
  · rw [← (h₁ y hy).2]
    exact (hd.1 y hy).congr_of_mem (fun s hs => (h₀ s hs).2.symm) hy
  · rw [← (h₁ y hy).2, ← (h₀ y hy).2]
    exact (hd.2.1 y hy).congr_of_mem (fun s hs => (h₁ s hs).2.symm) hy

end GiantVortex.ForwardTailGreen
end
