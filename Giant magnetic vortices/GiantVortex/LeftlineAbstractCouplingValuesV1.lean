module

public import GiantVortex.PrivateGaussianMomentsBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal coupling arithmetic over actual positive input values. No
physical profile is selected; the density envelopes are natural data. -/

public section

open Real Set

namespace GiantVortex.AbstractCouplingCoefficients

open PrivateGaussianMoments

private theorem density_product (r s b d : ℝ) {x : ℝ} (hx : 0 < x) :
    density r b x * density s d x = density (r + s) (b + d) x := by
  dsimp only [density]
  rw [Real.rpow_add hx]
  have he : exp (-b * x ^ 2) * exp (-d * x ^ 2) = exp (-(b + d) * x ^ 2) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    (x ^ r * exp (-b * x ^ 2)) * (x ^ s * exp (-d * x ^ 2)) =
      (x ^ r * x ^ s) * (exp (-b * x ^ 2) * exp (-d * x ^ 2)) := by ring
    _ = _ := by rw [he]

theorem coupling_values_and_density_bounds {x k D h0 p r Uh Up Cr : ℝ}
    (hx : 0 < x) (hD : 0 < D) (hh0 : 0 < h0) (hp : 0 < p) (hr : 0 ≤ r)
    (hCr : 0 ≤ Cr)
    (hh0upper : h0 ≤ Uh * density k k x)
    (hpupper : p ≤ Up * density (k - 2) k x)
    (hrbound : r ≤ (Cr / x) * h0) :
    let c : ℝ := h0 / (2 * D)
    let dc : ℝ := h0 / D
    let q : ℝ := c * p / D
    let σ : ℝ := r * p / h0
    0 < c ∧ 0 < dc ∧ 0 < q ∧ 0 ≤ σ ∧
      q * D = c * p ∧ dc * D = h0 ∧ 2 * c * D = h0 ∧
      |D * c * p| ≤ (Uh * Up / 2) * density (4 * ((k - 1) / 2)) (2 * k) x ∧
      σ ≤ (Cr * Up) * density (k - 3) k x := by
  let c : ℝ := h0 / (2 * D)
  let dc : ℝ := h0 / D
  let q : ℝ := c * p / D
  let σ : ℝ := r * p / h0
  have hc : 0 < c := div_pos hh0 (mul_pos (by norm_num) hD)
  have hdc : 0 < dc := div_pos hh0 hD
  have hq : 0 < q := div_pos (mul_pos hc hp) hD
  have hσ : 0 ≤ σ := div_nonneg (mul_nonneg hr hp.le) hh0.le
  have hprod : h0 * p ≤ (Uh * density k k x) * (Up * density (k - 2) k x) :=
    mul_le_mul hh0upper hpupper hp.le (hh0.le.trans hh0upper)
  have hdensity : density k k x * density (k - 2) k x =
      density (4 * ((k - 1) / 2)) (2 * k) x := by
    rw [density_product k (k - 2) k k hx]
    congr 1 <;> ring
  refine ⟨hc, hdc, hq, hσ, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne', ?_, ?_, ?_⟩
  · field_simp [hD.ne']
  · have heq : D * c * p = h0 * p / 2 := by
      dsimp only [c]
      field_simp [hD.ne']
    rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg hh0.le hp.le) (by norm_num))]
    calc
      h0 * p / 2 ≤ ((Uh * density k k x) * (Up * density (k - 2) k x)) / 2 :=
        div_le_div_of_nonneg_right hprod (by norm_num)
      _ = (Uh * Up / 2) * (density k k x * density (k - 2) k x) := by ring
      _ = _ := by rw [hdensity]
  · have hrp : r * p ≤ ((Cr / x) * h0) * p := mul_le_mul_of_nonneg_right hrbound hp.le
    have hratio : σ ≤ (Cr / x) * p := by
      apply (div_le_iff₀ hh0).2
      change r * p ≤ ((Cr / x) * p) * h0
      nlinarith only [hrp]
    have hshift : density (k - 2) k x = x * density (k - 3) k x := by
      have h := density_shift (k - 3) k hx
      rw [show k - 3 + 1 = k - 2 by ring] at h
      exact h
    calc
      σ ≤ (Cr / x) * p := hratio
      _ ≤ (Cr / x) * (Up * density (k - 2) k x) :=
        mul_le_mul_of_nonneg_left hpupper (div_nonneg hCr hx.le)
      _ = (Cr * Up) * density (k - 3) k x := by
        rw [hshift]
        field_simp [hx.ne']

end GiantVortex.AbstractCouplingCoefficients

end
