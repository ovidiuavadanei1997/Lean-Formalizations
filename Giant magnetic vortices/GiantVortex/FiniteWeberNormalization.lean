module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
namespace GiantVortex.FiniteWeberNormalization

/-- Initial zero growing-correction jets remove all quadratic error terms. -/
theorem endpoint_wronskian {D Dp G Gp w wp p : ℝ}
    (hW : D * Gp - Dp * G = 1) (hDG : D * G = 1 / (2 * p)) :
    (D * (1 + w)) * Gp - (Dp * (1 + w) + D * wp) * G =
      1 + w - wp / (2 * p) := by
  calc
    (D * (1 + w)) * Gp - (Dp * (1 + w) + D * wp) * G =
        (D * Gp - Dp * G) * (1 + w) - wp * (D * G) := by ring
    _ = 1 + w - wp / (2 * p) := by rw [hW, hDG]; ring

/-- The endpoint Wronskian is close to one and bounded away from zero. -/
theorem normalization_constant_bounds {p w wp c δ : ℝ}
    (hp : 0 < p) (_hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hw : |w| ≤ δ) (hwp : |wp| / p ≤ 2 * δ)
    (hc : c = 1 + w - wp / (2 * p)) :
    |c - 1| ≤ 2 * δ ∧ 1 / 2 ≤ c := by
  have hhalf : |wp / (2 * p)| ≤ δ := calc
    |wp / (2 * p)| = (|wp| / p) / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      ring
    _ ≤ δ := by linarith
  have hb := abs_le.mp hw
  have hhp := abs_le.mp hhalf
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩ <;> rw [hc] <;> linarith

/-- Rescaling only the growing solution keeps both correction errors small. -/
theorem rescaled_error_bounds {p w wp c δ : ℝ}
    (_hp : 0 < p) (hδ : 0 ≤ δ) (hc : 1 / 2 ≤ c)
    (hcδ : |c - 1| ≤ 2 * δ) (hw : |w| ≤ δ)
    (hwp : |wp| / p ≤ 2 * δ) :
    |(1 + w) / c - 1| ≤ 6 * δ ∧ |wp / c| / p ≤ 4 * δ := by
  have hcpos : 0 < c := by linarith
  have hvalue : |1 + w - c| ≤ 3 * δ := by
    have hw' := abs_le.mp hw
    have hc' := abs_le.mp hcδ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hval : |(1 + w) / c - 1| ≤ 6 * δ := by
    rw [div_sub_one hcpos.ne', abs_div, abs_of_pos hcpos]
    apply (div_le_iff₀ hcpos).mpr
    nlinarith
  have hder : |wp / c| / p ≤ 4 * δ := by
    rw [abs_div, abs_of_pos hcpos, div_right_comm]
    apply (div_le_iff₀ hcpos).mpr
    nlinarith
  exact ⟨hval, hder⟩

/-- Algebraic derivative error for the terminal recessive solution. -/
theorem recessive_slope_error {q w v δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hq : |q| ≤ δ) (hw : |w| ≤ δ) (hv : |v| ≤ 2 * δ) :
    |(-1 - q / 2) * (1 + w) + v + 1| ≤ 4 * δ := by
  have hprod : |q * w| ≤ δ * δ := by
    rw [abs_mul]
    exact mul_le_mul hq hw (abs_nonneg _) hδ
  have hqb := abs_le.mp hq
  have hwb := abs_le.mp hw
  have hvb := abs_le.mp hv
  have hpb := abs_le.mp hprod
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Algebraic derivative error for the stably normalized growing solution. -/
theorem growing_slope_error {q w v δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hq : |q| ≤ δ) (hw : |w| ≤ 6 * δ) (hv : |v| ≤ 4 * δ) :
    |(1 - q / 2) * (1 + w) + v - 1| ≤ 12 * δ := by
  have hprod : |q * w| ≤ δ * (6 * δ) := by
    rw [abs_mul]
    exact mul_le_mul hq hw (abs_nonneg _) hδ
  have hqb := abs_le.mp hq
  have hwb := abs_le.mp hw
  have hvb := abs_le.mp hv
  have hpb := abs_le.mp hprod
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Product differentiation with a model logarithmic slope, divided by its scale. -/
theorem normalized_derivative_identity {σ p pp M w wp : ℝ}
    (hp : p ≠ 0) (hM : M ≠ 0) :
    ((σ * p - pp / (2 * p)) * M * (1 + w) + M * wp) / (p * M) =
      (σ - (pp / p ^ 2) / 2) * (1 + w) + wp / p := by
  field_simp

/-- A safe common constant controls all six literal relative-error terms. -/
theorem six_error_bound_of_model_slopes
    {p pp D G dp gp ed eg edp egp δ : ℝ}
    (hp : 0 < p) (hD : D ≠ 0) (hG : G ≠ 0)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 4)
    (hpp : |pp| / p ^ 2 ≤ δ)
    (hed : |ed| ≤ δ) (heg : |eg| ≤ 6 * δ)
    (hedp : |edp| / p ≤ 2 * δ) (hegp : |egp| / p ≤ 4 * δ)
    (hdp : dp = (-p - pp / (2 * p)) * D * (1 + ed) + D * edp)
    (hgp : gp = (p - pp / (2 * p)) * G * (1 + eg) + G * egp) :
    |ed| + |eg| + |edp| / p + |egp| / p +
      |dp / (p * D) + 1| + |gp / (p * G) - 1| ≤ 64 * δ := by
  have hq : |pp / p ^ 2| ≤ δ := by
    simpa only [abs_div, abs_of_nonneg (sq_nonneg p)] using hpp
  have hvd : |edp / p| ≤ 2 * δ := by simpa only [abs_div, abs_of_pos hp] using hedp
  have hvg : |egp / p| ≤ 4 * δ := by simpa only [abs_div, abs_of_pos hp] using hegp
  have hdi : dp / (p * D) = (-1 - (pp / p ^ 2) / 2) * (1 + ed) + edp / p := by
    rw [hdp]
    simpa only [neg_one_mul] using (normalized_derivative_identity (σ := -1) hp.ne' hD)
  have hgi : gp / (p * G) = (1 - (pp / p ^ 2) / 2) * (1 + eg) + egp / p := by
    rw [hgp]
    simpa only [one_mul] using (normalized_derivative_identity (σ := 1) hp.ne' hG)
  have hdErr : |dp / (p * D) + 1| ≤ 4 * δ := by
    rw [hdi]
    exact recessive_slope_error hδ hsmall hq hed hvd
  have hgErr : |gp / (p * G) - 1| ≤ 12 * δ := by
    rw [hgi]
    exact growing_slope_error hδ hsmall hq heg hvg
  linarith

/-- Rescaling preserves a Robin relation without changing its model pair. -/
theorem rescale_robin {u up G Gp c : ℝ} (h : up * G = u * Gp) :
    (up / c) * G = (u / c) * Gp := by
  calc
    (up / c) * G = (up * G) / c := by ring
    _ = (u * Gp) / c := congrArg (fun z => z / c) h
    _ = (u / c) * Gp := by ring

/-- Dividing the growing branch by the nonzero raw Wronskian normalizes it. -/
theorem rescale_wronskian {d dp g gp c : ℝ}
    (hc : c ≠ 0) (hW : d * gp - dp * g = c) :
    d * (gp / c) - dp * (g / c) = 1 := by
  calc
    d * (gp / c) - dp * (g / c) = (d * gp - dp * g) / c := by ring
    _ = 1 := by rw [hW, div_self hc]

/-- The normalized growing branch has the stated correction factor. -/
theorem rescaled_value_identity (G w c : ℝ) :
    (G * (1 + w)) / c = G * (1 + ((1 + w) / c - 1)) := by
  ring

/-- Zero terminal correction jets preserve both terminal model data. -/
theorem terminal_jet_identity {D Dp w wp : ℝ} (hw : w = 0) (hwp : wp = 0) :
    D * (1 + w) = D ∧ Dp * (1 + w) + D * wp = Dp := by
  simp only [hw, hwp, add_zero, mul_one, mul_zero, and_self]

/-- A small relative correction preserves positivity of its model. -/
theorem corrected_value_pos {M w δ : ℝ}
    (hM : 0 < M) (hsmall : δ ≤ 1 / 4) (hw : |w| ≤ δ) :
    0 < M * (1 + w) := by
  exact mul_pos hM (by have h := (abs_le.mp hw).1; linarith)

/-- The corrected growing branch remains positive after stable rescaling. -/
theorem rescaled_value_pos {M w c δ : ℝ}
    (hM : 0 < M) (hsmall : δ ≤ 1 / 4) (hw : |w| ≤ δ) (hc : 1 / 2 ≤ c) :
    0 < (M * (1 + w)) / c := by
  exact div_pos (corrected_value_pos hM hsmall hw) (by linarith)

/-- Constant rescaling differentiates the correction without endpoint exceptions. -/
theorem rescaled_error_hasDerivWithinAt {s : Set ℝ} {x c wp : ℝ} {w : ℝ → ℝ}
    (hw : HasDerivWithinAt w wp s x) :
    HasDerivWithinAt (fun t => (1 + w t) / c - 1) (wp / c) s x := by
  exact ((hw.const_add 1).div_const c).sub_const 1

end GiantVortex.FiniteWeberNormalization
end
