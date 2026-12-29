module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar Gaussian value and logarithmic-velocity algebra for produced model/correction estimates. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.PrivateGaussianValueLogAlgebra

theorem square_mul_exp_neg_le_inv {c r : ℝ} (hc : 0 < c) :
    r ^ 2 * exp (-c * r ^ 2) ≤ 1 / c := by
  have he := Real.add_one_le_exp (c * r ^ 2)
  have hle : c * r ^ 2 ≤ exp (c * r ^ 2) := by linarith only [he]
  have hmul := mul_le_mul_of_nonneg_right hle (exp_pos (-c * r ^ 2)).le
  have hid : exp (c * r ^ 2) * exp (-c * r ^ 2) = 1 := by
    rw [← exp_add, show c * r ^ 2 + -c * r ^ 2 = 0 by ring, exp_zero]
  rw [hid] at hmul
  apply (le_div_iff₀ hc).2
  nlinarith only [hmul]

theorem value_log_transfer_bound
    (r c Cm Cl Kw Ks d e m w s L : ℝ)
    (hr : 1 ≤ r) (hc : 0 < c) (hCm : 0 ≤ Cm) (_hCl : 0 ≤ Cl)
    (hKw : 0 ≤ Kw) (hKs : 0 ≤ Ks) (hd : 0 < d) (hm : 0 < m)
    (hcut : 2 * Kw ≤ r ^ 2)
    (hmodel : |d / m - 1| ≤ Cm / r ^ 2)
    (hlog : |e / d - L| ≤ Cl / r ^ 3)
    (homega : |w - 1| ≤ Kw * exp (-c * r ^ 2) / r ^ 2)
    (hslope : |s| ≤ Ks * exp (-c * r ^ 2) / r) :
    0 < d * w ∧
      |d * w / m - 1| ≤ (Cm + (1 + Cm) * Kw) / r ^ 2 ∧
      |(e * w + d * s) / (d * w) - L| ≤ (Cl + 2 * Ks / c) / r ^ 3 := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hsqpos : 0 < r ^ 2 := sq_pos_of_pos hrpos
  have hsq : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have hexp : exp (-c * r ^ 2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg r))
  have hOm : |w - 1| ≤ Kw / r ^ 2 := homega.trans (by
    simpa only [mul_one] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hKw) hsqpos.le)
  have hsmall : |w - 1| ≤ 1 / 2 := hOm.trans ((div_le_iff₀ hsqpos).2 (by
    linarith only [hcut]))
  have hwlo : 1 / 2 ≤ w := by linarith only [(abs_le.mp hsmall).1]
  have hwpos : 0 < w := lt_of_lt_of_le (by norm_num) hwlo
  have hCmdiv : Cm / r ^ 2 ≤ Cm := by
    apply (div_le_iff₀ hsqpos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hCm
  have hratio : |d / m| ≤ 1 + Cm := by
    rw [abs_of_pos (div_pos hd hm)]
    have h := (le_abs_self (d / m - 1)).trans (hmodel.trans hCmdiv)
    linarith only [h]
  refine ⟨mul_pos hd hwpos, ?_, ?_⟩
  · have hid : d * w / m - 1 = (d / m) * (w - 1) + (d / m - 1) := by ring
    rw [hid]
    calc
      _ ≤ |d / m| * |w - 1| + |d / m - 1| := by
        simpa only [abs_mul] using abs_add_le ((d / m) * (w - 1)) (d / m - 1)
      _ ≤ (1 + Cm) * (Kw / r ^ 2) + Cm / r ^ 2 :=
        add_le_add (mul_le_mul hratio hOm (abs_nonneg _) (by positivity)) hmodel
      _ = (Cm + (1 + Cm) * Kw) / r ^ 2 := by ring
  · have hid : (e * w + d * s) / (d * w) - L = (e / d - L) + s / w := by
      field_simp [hd.ne', hwpos.ne']
      ring
    have hdiv : |s / w| ≤ 2 * |s| := by
      rw [abs_div, abs_of_pos hwpos]
      apply (div_le_iff₀ hwpos).2
      nlinarith only [mul_le_mul_of_nonneg_left hwlo (abs_nonneg s)]
    have hslopethree : |s| ≤ (Ks / c) / r ^ 3 := by
      calc
        |s| ≤ Ks * exp (-c * r ^ 2) / r := hslope
        _ = (Ks * (r ^ 2 * exp (-c * r ^ 2))) / r ^ 3 := by
          field_simp [hrpos.ne']
        _ ≤ (Ks * (1 / c)) / r ^ 3 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (square_mul_exp_neg_le_inv hc) hKs)
            (pow_pos hrpos 3).le
        _ = (Ks / c) / r ^ 3 := by ring
    rw [hid]
    calc
      _ ≤ |e / d - L| + |s / w| := abs_add_le _ _
      _ ≤ Cl / r ^ 3 + 2 * |s| := add_le_add hlog hdiv
      _ ≤ Cl / r ^ 3 + 2 * ((Ks / c) / r ^ 3) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hslopethree (by norm_num)) _
      _ = (Cl + 2 * Ks / c) / r ^ 3 := by ring

/-- The eventual cutoff is produced from Kw; no smallness premise is imposed
on the source perturbation or on the produced correction. -/
theorem value_log_transfer_eventually
    (c Cm Cl Kw Ks : ℝ) (hc : 0 < c) (hCm : 0 ≤ Cm) (hCl : 0 ≤ Cl)
    (hKw : 0 ≤ Kw) (hKs : 0 ≤ Ks)
    (d e m w s L : ℝ → ℝ)
    (hdata : ∀ᶠ r : ℝ in atTop,
      0 < d r ∧ 0 < m r ∧
      |d r / m r - 1| ≤ Cm / r ^ 2 ∧
      |e r / d r - L r| ≤ Cl / r ^ 3 ∧
      |w r - 1| ≤ Kw * exp (-c * r ^ 2) / r ^ 2 ∧
      |s r| ≤ Ks * exp (-c * r ^ 2) / r) :
    ∀ᶠ r : ℝ in atTop, 0 < d r * w r ∧
      |d r * w r / m r - 1| ≤ (Cm + (1 + Cm) * Kw) / r ^ 2 ∧
      |(e r * w r + d r * s r) / (d r * w r) - L r| ≤
        (Cl + 2 * Ks / c) / r ^ 3 := by
  filter_upwards [hdata, eventually_ge_atTop (max 1 (2 * Kw))] with r hd hr
  have hrone : 1 ≤ r := (le_max_left _ _).trans hr
  have hrK : 2 * Kw ≤ r := (le_max_right _ _).trans hr
  have hcut : 2 * Kw ≤ r ^ 2 := by nlinarith only [hrone, hrK]
  exact value_log_transfer_bound r c Cm Cl Kw Ks (d r) (e r) (m r) (w r) (s r) (L r)
    hrone hc hCm hCl hKw hKs hd.1 hd.2.1 hcut hd.2.2.1 hd.2.2.2.1
    hd.2.2.2.2.1 hd.2.2.2.2.2

end GiantVortex.PrivateGaussianValueLogAlgebra

end
