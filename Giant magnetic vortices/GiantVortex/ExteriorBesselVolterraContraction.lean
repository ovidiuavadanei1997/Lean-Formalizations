module

public import GiantVortex.ExteriorBesselVolterraOperator
public import GiantVortex.CompleteSubsetContraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform cutoff and closed-ball contraction for the actual exterior map. -/

public section
open Set Filter
open scoped Topology NNReal
namespace GiantVortex

/-- One positive radius and one cutoff make both Volterra bounds small,
uniformly for every later cutoff and all amplitudes with a prescribed bound. -/
theorem exists_volterra_contraction_cutoff {ρ C M : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∃ Y₀ : Ioi (0 : ℝ), ∀ Y : ℝ, (Y₀ : ℝ) ≤ Y →
      C * M + C * (17 * r ^ 2 + 7 * r ^ 3) * Real.exp (-(3 * ρ) * Y) ≤ r ∧
      C * (34 * r + 21 * r ^ 2) * Real.exp (-(3 * ρ) * Y) ≤ (1 / 3 : ℝ) := by
  let r := 3 * C * M + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  let D := 34 * r + 21 * r ^ 2 + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hdecay : Tendsto (fun Y : ℝ => Real.exp (-(3 * ρ) * Y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos (by norm_num) hρ)))
  have hlimit : Tendsto (fun Y : ℝ => C * D * Real.exp (-(3 * ρ) * Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul (C * D)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlimit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  refine ⟨r, hr, ⟨max 1 K, lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩, ?_⟩
  intro Y hY
  have hsmall : C * D * Real.exp (-(3 * ρ) * Y) ≤ 1 / 3 :=
    (hK Y ((le_max_right _ _).trans hY)).le
  have hpoly : 17 * r ^ 2 + 7 * r ^ 3 ≤ r * D := by
    have hpos : 0 ≤ r * (17 * r + 14 * r ^ 2 + 1) := by positivity
    dsimp only [D]
    nlinarith only [hpos]
  constructor
  · have hpart : C * (17 * r ^ 2 + 7 * r ^ 3) * Real.exp (-(3 * ρ) * Y) ≤ r / 3 := by
      calc
        _ ≤ C * (r * D) * Real.exp (-(3 * ρ) * Y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC.le) (Real.exp_pos _).le
        _ = r * (C * D * Real.exp (-(3 * ρ) * Y)) := by ring
        _ ≤ r * (1 / 3) := mul_le_mul_of_nonneg_left hsmall hr.le
        _ = _ := by ring
    have hrdef : r = 3 * C * M + 1 := rfl
    linarith only [hpart, hrdef, hr]
  · calc
      _ ≤ C * D * Real.exp (-(3 * ρ) * Y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) hC.le) (Real.exp_pos _).le
      _ ≤ _ := hsmall

/-- The actual Volterra operator contracts a common ball for every bounded
amplitude range, with a classical exterior fixed point in that same ball. -/
theorem exists_uniform_contractive_volterra_operator (ρ M : ℝ)
    (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∃ Y₀ : Ioi (0 : ℝ), ∃ r : ℝ, 0 < r ∧
      ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ), (Y₀ : ℝ) ≤ (Y : ℝ) →
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n,
      ∃ T : ℝ → ℝ → ExteriorC2Space β Y → ExteriorC2Space β Y,
        (∀ Ahat Bhat z, ExteriorVolterraRelation n hn R
          (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat)
          z (T Ahat Bhat z)) ∧
        ∀ Ahat Bhat, |Ahat| + |Bhat| ≤ M →
          MapsTo (T Ahat Bhat) (Metric.closedBall 0 r) (Metric.closedBall 0 r) ∧
          LipschitzOnWith (1 / 3 : ℝ≥0) (T Ahat Bhat) (Metric.closedBall 0 r) ∧
          ∃ z : ExteriorC2Space β Y,
            z ∈ Metric.closedBall 0 r ∧ T Ahat Bhat z = z ∧ ExteriorEquations R z ∧
            ∀ w : ExteriorC2Space β Y, w ∈ Metric.closedBall 0 r → T Ahat Bhat w = w → w = z := by
  obtain ⟨C, hC, hop⟩ := exists_uniform_volterra_operator ρ hρ
  obtain ⟨r, hr, Y₀, hsmall⟩ := exists_volterra_contraction_cutoff hρ hC hM
  refine ⟨Y₀, r, hr, ?_⟩
  intro β R Y hY hgap hR hmR hμR n hn
  obtain ⟨T, hT, hsize, hdiff⟩ := hop β R Y hgap hR hmR hμR n hn
  refine ⟨T, hT, ?_⟩
  intro Ahat Bhat hAB
  have hmap : MapsTo (T Ahat Bhat) (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
    intro z hz
    have hzn : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have hp : 17 * ‖z‖ ^ 2 + 7 * ‖z‖ ^ 3 ≤ 17 * r ^ 2 + 7 * r ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn 2) (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn 3) (by norm_num))
    exact mem_closedBall_zero_iff.mpr ((hsize Ahat Bhat z).1.trans
      ((add_le_add (mul_le_mul_of_nonneg_left hAB hC.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) (Real.exp_pos _).le)).trans
          (hsmall Y hY).1))
  have hdist (z : ExteriorC2Space β Y) (hz : z ∈ Metric.closedBall 0 r)
      (v : ExteriorC2Space β Y) (hv : v ∈ Metric.closedBall 0 r) :
      dist (T Ahat Bhat z) (T Ahat Bhat v) ≤ (1 / 3 : ℝ) * dist z v := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hdiff Ahat Bhat r z v hz hv).trans
      (mul_le_mul_of_nonneg_right (hsmall Y hY).2 (norm_nonneg _))
  have hLip : LipschitzOnWith (1 / 3 : ℝ≥0) (T Ahat Bhat) (Metric.closedBall 0 r) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (by
      intro z hz v hv
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hdist z hz v hv)
  obtain ⟨z, hz, huniq⟩ := existsUnique_fixedPoint_in_complete_set
    Metric.isClosed_closedBall.isComplete
    (show (Metric.closedBall (0 : ExteriorC2Space β Y) r).Nonempty from
      ⟨0, mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hr.le)⟩)
    (T Ahat Bhat) hmap hdist
  exact ⟨hmap, hLip, z, hz.1, hz.2, (hsize Ahat Bhat z).2 hz.2,
    fun w hw hfix => huniq w ⟨hw, hfix⟩⟩

end GiantVortex
end
