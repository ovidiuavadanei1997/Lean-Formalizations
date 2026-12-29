module

public import GiantVortex.ScalarRiccatiComparison
public import GiantVortex.RiccatiInnerAbsorption
public import GiantVortex.LogarithmicWindowExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic backward Riccati absorption on a doubled logarithmic window. -/

public section
open Set
namespace GiantVortex.ActualScalarComparisonInputs

/-- The endpoint term at twice the window is absorbed using the logarithmic cutoff. -/
theorem inner_slope_bound {K R Λ l A B : ℝ} {d dp dm dmp V W : ℝ → ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hKL : K < Λ) (hΛR : Λ ≤ R)
    (hl : 0 < l) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlog : Real.log R ≤ l * Λ ^ 2)
    (hd : ∀ x ∈ Icc K (2 * Λ), HasDerivWithinAt d (dp x) (Icc K (2 * Λ)) x)
    (hdp : ∀ x ∈ Icc K (2 * Λ), HasDerivWithinAt dp (V x * d x) (Icc K (2 * Λ)) x)
    (hdm : ∀ x ∈ Icc K (2 * Λ), HasDerivWithinAt dm (dmp x) (Icc K (2 * Λ)) x)
    (hdmp : ∀ x ∈ Icc K (2 * Λ), HasDerivWithinAt dmp (W x * dm x) (Icc K (2 * Λ)) x)
    (hregular : ∀ x ∈ Icc K (2 * Λ), 0 < d x ∧
      l * (1 + x) ≤ -dp x / d x ∧ |dp x| ≤ B * (1 + x) * d x)
    (hmodel : ∀ x ∈ Icc K (2 * Λ), 0 < dm x ∧
      l * (1 + x) ≤ -dmp x / dm x ∧ |dmp x| ≤ B * (1 + x) * dm x)
    (hVW : ContinuousOn (fun x => V x - W x) (Icc K (2 * Λ)))
    (hcoeff : ∀ x ∈ Icc K (2 * Λ), |V x - W x| ≤ A / R * (1 + x) ^ 3) :
    ∀ x ∈ Icc K Λ, |-dp x / d x - -dmp x / dm x| ≤
      (A * (4 / l + 4 / l ^ 2) + 3 * (B + B)) / R * (1 + x) ^ 2 := by
  have hΛ : 0 < Λ := (zero_lt_one.trans_le hK).trans hKL
  have hrlog : ∀ x ∈ Icc K (2 * Λ), |-dp x / d x| ≤ B * (1 + x) := fun x hx =>
    by simpa only [abs_div, abs_neg, abs_of_pos (hregular x hx).1] using
      (div_le_iff₀ (hregular x hx).1).mpr (hregular x hx).2.2
  have hmlog : ∀ x ∈ Icc K (2 * Λ), |-dmp x / dm x| ≤ B * (1 + x) := fun x hx =>
    by simpa only [abs_div, abs_neg, abs_of_pos (hmodel x hx).1] using
      (div_le_iff₀ (hmodel x hx).1).mpr (hmodel x hx).2.2
  have hT : 2 * Λ ∈ Icc K (2 * Λ) := ⟨by linarith only [hKL, hΛ], le_rfl⟩
  have hterm : |-dp (2 * Λ) / d (2 * Λ) - -dmp (2 * Λ) / dm (2 * Λ)| ≤
      (B + B) * (1 + 2 * Λ) :=
    ((abs_sub _ _).trans (add_le_add (hrlog _ hT) (hmlog _ hT))).trans_eq (add_mul _ _ _).symm
  have hsum : ∀ x ∈ Icc K (2 * Λ), 2 * l * x ≤ -dp x / d x + -dmp x / dm x :=
    fun x hx => by nlinarith only [(hregular x hx).2.1, (hmodel x hx).2.1, hl]
  have hfinite := scalar_riccati_comparison hK hl hA (zero_lt_one.trans_le hR)
    (fun x hx => (hd x hx).continuousWithinAt) (fun x hx => (hdp x hx).continuousWithinAt)
    (fun x hx => (hdm x hx).continuousWithinAt) (fun x hx => (hdmp x hx).continuousWithinAt)
    hVW (fun x hx => (hregular x hx).1) (fun x hx => (hmodel x hx).1)
    (fun x hx => (hd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx => (hdp x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx => (hdm x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx => (hdmp x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hsum hcoeff hterm
  exact fun x hx => riccati_inner_absorption hR hΛ.le hΛR
    ((zero_le_one.trans hK).trans hx.1) hx.2 hl.le hlog (add_nonneg hB hB)
    (hfinite x ⟨hx.1, hx.2.trans (by linarith only [hΛ])⟩)

end GiantVortex.ActualScalarComparisonInputs
end
