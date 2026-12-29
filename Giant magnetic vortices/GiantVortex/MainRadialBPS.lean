module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.Frozen.RadialMinimizerExistenceV1
import GiantVortex.MainRadialBPSCompletion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Saturation of the Bogomolny bound from Proposition 2.1.
The difference of the two squared residuals, scaled by the squared radius,
is nonincreasing by the differential equations. A nonzero value anywhere
would force infinite energy at one end of the positive ray. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.MainRadialBPS

private theorem nonpos_of_divergence {s : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hs : MeasurableSet s) (hpos : s ⊆ Ioi 0)
    (hinv : ¬ IntegrableOn (fun r => r⁻¹) s) (hg : IntegrableOn g (Ioi 0))
    (hl : ∀ r ∈ s, c ≤ r * g r) : c ≤ 0 := by
  refine le_of_not_gt fun hc => hinv
    (Integrable.mono' ((hg.mono_set hpos).div_const c) measurable_id.inv.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem hs] with r hr
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos hr)), le_div_iff₀ hc,
    inv_mul_le_iff₀ (hpos hr)]
  exact hl r hr

private theorem eq_zero_of_antitone {Q g : ℝ → ℝ}
    (hm : AntitoneOn Q (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ r ∈ Ioi (0 : ℝ), |Q r| ≤ r * g r) :
    EqOn Q (fun _ => 0) (Ioi 0) :=
  fun x (hx : 0 < x) =>
    let hd : ¬ IntegrableOn (fun r => r⁻¹) (Ioc 0 x) :=
      fun hi => ((intervalIntegrable_inv_iff.mp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr hi)).elim
          hx.ne fun h0 => h0 left_mem_uIcc)
    le_antisymm
      (nonpos_of_divergence measurableSet_Ioc Ioc_subset_Ioi_self hd hg fun r hr =>
        (hm hr.1 hx hr.2).trans ((le_abs_self _).trans (hb r hr.1)))
      (neg_nonpos.mp (nonpos_of_divergence measurableSet_Ioi (Ioi_subset_Ioi hx.le)
        not_integrableOn_Ioi_inv hg fun r hr =>
          (neg_le_neg (hm hx (hx.trans hr) hr.le)).trans
            ((neg_le_abs _).trans (hb r (hx.trans hr)))))

private theorem residuals_zero {F H a g : ℝ → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (ha : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ a r)
    (hg : IntegrableOn g (Ioi 0))
    (hS : ∀ r ∈ Ioi (0 : ℝ), F r ^ 2 + H r ^ 2 / 2 = r * g r)
    (hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun t => F t ^ 2 - H t ^ 2 / 2)
      (-(2 * k * a r * F r ^ 2 + H r ^ 2) / r) r) :
    ∀ r ∈ Ioi (0 : ℝ), F r = 0 ∧ H r = 0 := by
  let Q := fun t => F t ^ 2 - H t ^ 2 / 2
  have hn (r : ℝ) (hr : 0 < r) : 0 ≤ 2 * k * a r * F r ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hk) (ha r hr)) (sq_nonneg _)
  have hm : AntitoneOn Q (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr =>
        let h : 0 < r := interior_subset hr
        (hd r h).deriv.trans_le (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (add_nonneg (hn r h) (sq_nonneg _))) h.le))
  have hz : EqOn Q (fun _ => 0) (Ioi 0) :=
    eq_zero_of_antitone hm hg fun r hr =>
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two),
          hS r hr])
  intro r hr
  have he : -(2 * k * a r * F r ^ 2 + H r ^ 2) / r = 0 :=
    (hd r hr).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (hz.eventuallyEq_of_mem (Ioi_mem_nhds hr)))
  have hH : H r ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg (hn r hr) (sq_nonneg _)).mp
      (neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (ne_of_gt hr))) |>.2
  exact ⟨eq_zero_of_pow_eq_zero
    ((sub_eq_zero.mp (hz hr)).trans (by rw [hH, zero_div])), eq_zero_of_pow_eq_zero hH⟩

private theorem balance_deriv {F H : ℝ → ℝ} {a φ k r : ℝ}
    (hF : HasDerivAt F (-(k * a / r) * F r - φ * H r) r)
    (hH : HasDerivAt H (H r / r - 2 * φ * F r) r) :
    HasDerivAt (fun t => F t ^ 2 - H t ^ 2 / 2)
      (-(2 * k * a * F r ^ 2 + H r ^ 2) / r) r := by
  convert (hF.pow 2).fun_sub ((hH.pow 2).div_const 2) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv]
  ring

private theorem positive_jets {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hr : 0 < r) :
    HasDerivAt f (deriv f r) r ∧ HasDerivAt (deriv f) (deriv (deriv f) r) r :=
  ⟨((hf.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt,
    ((hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by simp)).differentiableOn_one.differentiableAt
      (Ioi_mem_nhds hr)).hasDerivAt⟩

variable {n : ℕ} {U : (ℝ → ℝ) × (ℝ → ℝ)}

theorem first_order_of_minimum (hn : 1 ≤ n) (hU : RadialAdmissible n 1 U)
    (hmin : ∀ V, RadialAdmissible n 1 V → radialEnergy n 1 U ≤ radialEnergy n 1 V) :
    ∀ r ∈ Ioi (0 : ℝ), (n : ℝ) / r * deriv U.2 r = U.1 r ^ 2 - 1 ∧
      deriv U.1 r = (n : ℝ) / r * U.2 r * U.1 r := by
  obtain ⟨hφ, ha, hODE, _⟩ :=
    (radial_minimizer_exists n hn 1 zero_lt_one).2 U hU hmin
  let F := fun r => r * deriv U.1 r - (n : ℝ) * U.2 r * U.1 r
  let H := fun r => (n : ℝ) * deriv U.2 r - r * (U.1 r ^ 2 - 1)
  have hF (r : ℝ) (hr : 0 < r) :
      HasDerivAt F (-((n : ℝ) * U.2 r / r) * F r - U.1 r * H r) r := by
    convert ((hasDerivAt_id' r).fun_mul (positive_jets hφ hr).2).fun_sub
      (((positive_jets ha hr).1.const_mul (n : ℝ)).fun_mul (positive_jets hφ hr).1) using 1
    rw [eq_sub_of_add_eq (hODE r hr).1]
    dsimp only [F, H]
    field_simp
    ring
  have hH (r : ℝ) (hr : 0 < r) :
      HasDerivAt H (H r / r - 2 * U.1 r * F r) r := by
    convert ((positive_jets ha hr).2.const_mul (n : ℝ)).fun_sub
      ((hasDerivAt_id' r).fun_mul (((positive_jets hφ hr).1.pow 2).sub_const 1)) using 1
    simp only [eq_add_of_sub_eq (hODE r hr).2, Pi.pow_apply, F, H, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    field_simp
    ring
  have hz : ∀ r ∈ Ioi (0 : ℝ), F r = 0 ∧ H r = 0 := by
    refine residuals_zero (Nat.cast_nonneg n) (a := U.2)
      (fun r hr => (hU.2.2.2.1 r hr).2) (completion hU).1 ?_
      (fun r hr => balance_deriv (hF r hr) (hH r hr))
    intro r hr
    dsimp only [F, H]
    field_simp [ne_of_gt hr]
    exact add_comm _ _
  intro r hr
  simp only [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hr), eq_div_iff (ne_of_gt hr),
    mul_comm _ r]
  exact ⟨sub_eq_zero.mp (hz r hr).2, sub_eq_zero.mp (hz r hr).1⟩

/-- The exact critical-coupling tension in Theorem 1.1 at every positive winding. -/
theorem tension_eq :
    ∀ n : ℕ, 1 ≤ n → ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n 1 U →
      (∀ V, RadialAdmissible n 1 V → radialEnergy n 1 U ≤ radialEnergy n 1 V) →
        radialEnergy n 1 U = (n : ℝ) := by
  intro n hn U hU hmin
  refine (completion hU).2.trans (add_eq_right.mpr (integral_eq_zero_of_ae ?_))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  obtain ⟨ha, hφ⟩ := first_order_of_minimum hn hU hmin r hr
  simp [ha, hφ]

end GiantVortex.MainRadialBPS
end
