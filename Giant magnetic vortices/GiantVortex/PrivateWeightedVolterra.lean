module

public import GiantVortex.PrivateVolterraOperator
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the finite-mass solver to arbitrary continuous weighted-L1 q.
The signed q kernel and its positive density are literal formulas. -/

public section

open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateWeightedVolterra

open PrivateVolterraOperator

@[expose] noncomputable def clampScalar {c : ℝ} (q : C(Iic c, ℝ)) (t : ℝ) : ℝ :=
  q ⟨min t c, min_le_right t c⟩

theorem clampScalar_continuous {c : ℝ} (q : C(Iic c, ℝ)) : Continuous (clampScalar q) :=
  q.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)

@[expose] noncomputable def weight (t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2))⁻¹

theorem weight_pos (t : ℝ) : 0 < weight t := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  positivity

theorem weight_continuous : Continuous weight := by
  change Continuous (fun t : ℝ => (Real.sqrt (1 + t ^ 2))⁻¹)
  have hs : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) :=
    (continuous_const.add (continuous_id.pow 2)).sqrt
  exact hs.inv₀ (fun t => ne_of_gt (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))))

@[expose] noncomputable def density {c : ℝ} (q : C(Iic c, ℝ)) (t : ℝ) : ℝ :=
  16 * weight t * |clampScalar q t|

@[expose] noncomputable def weightedKernel {c : ℝ} (K : ℝ → ℝ → ℝ)
    (q : C(Iic c, ℝ)) (x t : ℝ) : ℝ := K x t * clampScalar q t

theorem density_continuous {c : ℝ} (q : C(Iic c, ℝ)) : Continuous (density q) :=
  (continuous_const.mul weight_continuous).mul (clampScalar_continuous q).abs

theorem density_nonneg {c : ℝ} (q : C(Iic c, ℝ)) (t : ℝ) : 0 ≤ density q t :=
  mul_nonneg (mul_nonneg (by norm_num) (weight_pos t).le) (abs_nonneg _)

theorem density_integrable {c : ℝ} (q : C(Iic c, ℝ))
    (hq : IntegrableOn (fun t => weight t * |clampScalar q t|) (Iic c)) :
    IntegrableOn (density q) (Iic c) := by
  have he : density q = (fun t => 16 * (weight t * |clampScalar q t|)) := by
    funext t
    exact mul_assoc 16 (weight t) |clampScalar q t|
  rw [he]
  exact hq.const_mul 16

theorem weightedKernel_continuous {c : ℝ} (K : ℝ → ℝ → ℝ)
    (q : C(Iic c, ℝ)) (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => weightedKernel K q p.1 p.2) :=
  hK.mul ((clampScalar_continuous q).comp continuous_snd)

theorem norm_weightedKernel_le {c : ℝ} (K : ℝ → ℝ → ℝ)
    (q : C(Iic c, ℝ))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ 16 * weight t)
    (x : ℝ) (hx : x ≤ c) (t : ℝ) (ht : t ≤ c) :
    ‖weightedKernel K q x t‖ ≤ density q t := by
  rw [weightedKernel, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x hx t ht) (abs_nonneg _)

theorem weightedKernel_eq_zero {c : ℝ} (K : ℝ → ℝ → ℝ)
    (q : C(Iic c, ℝ))
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (x : ℝ) (hx : x ≤ c) (t : ℝ) (ht : x < t) :
    weightedKernel K q x t = 0 := by
  rw [weightedKernel, hz x hx t ht, zero_mul]

end GiantVortex.PrivateWeightedVolterra

end
