module

public import GiantVortex.SaturatingBesselKernel
public import GiantVortex.SaturatingGreenEquation
public import GiantVortex.SaturatingGreenIntegralBounds
public import GiantVortex.RadialTailGreenJets
public import GiantVortex.PlanarTailGreenJets
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two literal forward responses for the same source. The
first two rows are integrated separately. The inhomogeneities then cancel
in the second derivative. -/

public section
open Set MeasureTheory
namespace GiantVortex.ForwardTailGreen

/-- Uniform in the order and rate. The stronger rate q + 4δ survives the
integral, since the displacement polynomial is integrable against the
remaining exponential. The last derivative at K is a within derivative. -/
theorem exists_uniform_saturating_green_jets (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K R q : ℝ, 1 ≤ K → 1 ≤ R → ρ ≤ q → q ≤ 4 → 8 ≤ q * R →
    ∀ ν : Fin 2, ∀ M : ℝ, 0 ≤ M → ∀ F : ℝ → ℝ, ContinuousOn F (Ici K) →
    (∀ s ∈ Ici K, |F s| ≤ M * Real.exp (-(q + 4 * δ) * s)) →
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * z) * Real.cosh t)
    let g : ℝ → ℝ := fun z => ModifiedBessel.I ν.val (q * z)
    let G : ℝ → ℝ → ℝ := fun y s =>
      (R + s) * (f (R + y) * g (R + s) - g (R + y) * f (R + s))
    let P : ℝ → ℝ → ℝ := fun y s => Real.sinh (q * (s - y)) / q
    ∀ y ∈ Ici K, IntegrableOn (fun s => G y s * F s) (Ici y) ∧
      IntegrableOn (fun s => P y s * F s) (Ici y) ∧
      ∀ j : ℕ, j ≤ 2 →
        |iteratedDerivWithin j (fun z =>
          (∫ s in Ici z, G z s * F s) - ∫ s in Ici z, P z s * F s) (Ici K) y| ≤
          C * M * min ((1 + y - K) / (R + K)) 1 * Real.exp (-(q + 4 * δ) * y) := by
  obtain ⟨B, hB, hrow⟩ := ModifiedBessel.exists_uniform_translated_green_rows ρ hρ
  let A := 2800 / ρ ^ 2
  let L := (1 + 1 / δ) ^ 3 / δ
  have hA : 0 < A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨16 * (A * L) + 2 * (B * L), by positivity, ?_⟩
  intro K R q hK hR hq hq4 hx ν M hM F hF hFb f g G P y hy
  let D : ℝ → ℝ → ℝ := fun z s =>
    (R + s) * (deriv f (R + z) * g (R + s) - deriv g (R + z) * f (R + s))
  let Q : ℝ → ℝ → ℝ := fun z s => -Real.cosh (q * (s - z))
  let w : ℝ → ℝ := fun z => ∫ s in Ici z, G z s * F s
  let w1 : ℝ → ℝ := fun z => ∫ s in Ici z, D z s * F s
  let v : ℝ → ℝ := fun z => ∫ s in Ici z, P z s * F s
  let v1 : ℝ → ℝ := fun z => ∫ s in Ici z, Q z s * F s
  let W := min ((1 + y - K) / (R + K)) 1
  let E := Real.exp (-(q + 4 * δ) * y)
  have hc : 0 < 4 * δ := by positivity
  have hq₀ := hρ.trans_le hq
  have hx₀ : 1 ≤ q * R := (by norm_num : (1 : ℝ) ≤ 8).trans hx
  have hy₀ : 0 ≤ y := (zero_le_one.trans hK).trans hy
  have hu : 1 ≤ R + y := hR.trans (le_add_of_nonneg_right hy₀)
  have hW : 1 / (R + y) ≤ W := saturating_weight_reciprocal K R y hK hR hy
  have hW₀ := (div_nonneg zero_le_one (zero_le_one.trans hu)).trans hW
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hw := radial_response_jets ν hq₀ hK hR hx₀ hc hM hF hFb
  have hv := planar_response_jets hq₀ hc hM hF hFb
  obtain ⟨hi, hi1, hdw, hdw1⟩ := hw y hy
  obtain ⟨hj, hj1, hdv, hdv1⟩ := hv y hy
  refine ⟨hi, hj, ?_⟩
  have hFy (s : ℝ) (hs : s ∈ Ici y) := hFb s (le_trans hy hs)
  have hr (s : ℝ) (hs : s ∈ Ici y) :=
    hrow ⟨q, hq₀⟩ hq hq4 R y s hR hy₀ hs hx₀ ν
  have hs (s : ℝ) (ht : s ∈ Ici y) :
      |G y s - P y s| + |D y s - Q y s| ≤ A * (1 + s - y) ^ 2 *
        Real.exp (q * (s - y)) * min ((1 + s - K) / (R + K)) 1 := by
    dsimp only [Q]
    rw [sub_neg_eq_add]
    exact ModifiedBessel.saturating_green_rows hρ K R y s q ν hK hR hy ht hq hq4 hx
  have h₀ : |w y - v y| ≤ A * L * M * W * E :=
    saturating_row_integral_bound (D := G y) (P := P y) hK hR hy hδ hA.le hM hi hj
      (fun s ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hs s ht)) hFy
  have h₁ : |w1 y - v1 y| ≤ A * L * M * W * E :=
    saturating_row_integral_bound (D := D y) (P := Q y) hK hR hy hδ hA.le hM hi1 hj1
      (fun s ht => (le_add_of_nonneg_left (abs_nonneg _)).trans (hs s ht)) hFy
  have hle : A * L * M * W * E ≤ (16 * (A * L) + 2 * (B * L)) * M * W * E := by
    have hh : A * L ≤ 16 * (A * L) + 2 * (B * L) := by
      linarith only [mul_pos hA hL, mul_pos hB hL]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh hM) hW₀) hE
  intro j hj₂
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [iteratedDerivWithin_zero]
    exact h₀.trans hle
  · rw [iteratedDerivWithin_one]
    have he : derivWithin (fun t => w t - v t) (Ici K) y = w1 y - v1 y :=
      (hdw.sub hdv).derivWithin (uniqueDiffOn_Ici K y hy)
    exact (congrArg abs he).trans_le (h₁.trans hle)
  · have hb : |w y| ≤ B * L * M * E := affine_row_integral_bound (D := G y)
      hδ hB.le hM hi (fun s ht => (hr s ht).1) hFy
    have hb1 : |w1 y| ≤ B * L * M * E := affine_row_integral_bound (D := D y)
      hδ hB.le hM hi1 (fun s ht => (hr s ht).2) hFy
    have heq := response_difference_second (w := w) (v := v) (w1 := w1) (v1 := v1)
      (R := R) (q := q) (F := F y) ν hy
      (fun t ht => (hw t ht).2.2.1) (fun t ht => (hv t ht).2.2.1) hdw1 hdv1
    change |iteratedDerivWithin 2 (fun t => w t - v t) (Ici K) y| ≤
      (16 * (A * L) + 2 * (B * L)) * M * W * E
    rw [heq]
    exact (response_difference_second_bound ν hu hq₀ hq4 hW hb hb1 h₀).trans_eq (by ring)

end GiantVortex.ForwardTailGreen
end
