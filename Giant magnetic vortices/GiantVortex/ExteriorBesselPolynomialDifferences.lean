module

public import GiantVortex.ExteriorBesselPolynomialSources
public import GiantVortex.CHMOPolynomialBounds
import GiantVortex.ExteriorBesselParameterDomain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pointwise polynomial differences on genuine exterior norm balls.
These are forcing estimates, not estimates for an assumed nonlinear operator. -/

noncomputable section
public section
open Set
namespace GiantVortex.ExteriorPolynomial

private theorem monomial_difference_bound {m μ t Y w c x h u v A : ℝ} (k l : ℕ)
    (hb : |(Real.exp (m * t) * x) ^ k * (Real.exp (μ * t) * h) ^ l -
      (Real.exp (m * t) * u) ^ k * (Real.exp (μ * t) * v) ^ l| ≤ A)
    (hc : 0 ≤ c) (hg : w + c ≤ (k : ℝ) * m + (l : ℝ) * μ)
    (hY0 : 0 ≤ Y) (hY : Y ≤ t) :
    Real.exp (w * t) * |x ^ k * h ^ l - u ^ k * v ^ l| ≤
      A * Real.exp (-c * Y) := by
  have hscaled : |Real.exp (((k : ℝ) * m + (l : ℝ) * μ) * t) *
      (x ^ k * h ^ l - u ^ k * v ^ l)| ≤ A := by
    rw [mul_sub, scaled_monomial, scaled_monomial]
    exact hb
  exact (restore_bound hscaled (by linarith only [hg, hc]) hY).trans
    (mul_le_mul_of_nonneg_left (cutoff_decay_mono hY0 (by linarith only [hg]))
      ((abs_nonneg _).trans hb))

/-- Magnetic polynomial differences retain a common positive decay margin. -/
theorem magnetic_difference_of_scaled {m μ ρ t Y x h u v r D : ℝ}
    (hx : |Real.exp (m * t) * x| ≤ r)
    (hh : |Real.exp (μ * t) * h| ≤ r)
    (hv : |Real.exp (μ * t) * v| ≤ r)
    (hxu : |Real.exp (m * t) * (x - u)| ≤ D)
    (hhv : |Real.exp (μ * t) * (h - v)| ≤ D)
    (hρ : 0 < ρ) (hgap : 4 * ρ < min μ (2 * m - μ))
    (hY0 : 0 ≤ Y) (hY : Y ≤ t) :
    Real.exp ((m + ρ) * t) *
      |(-4 * x * h + 2 * x * h ^ 2) - (-4 * u * v + 2 * u * v ^ 2)| ≤
      (8 * r + 6 * r ^ 2) * D * Real.exp (-(3 * ρ) * Y) := by
  have nx : ‖Real.exp (m * t) * x‖ ≤ r := by simpa only [Real.norm_eq_abs] using hx
  have nh : ‖Real.exp (μ * t) * h‖ ≤ r := by simpa only [Real.norm_eq_abs] using hh
  have nv : ‖Real.exp (μ * t) * v‖ ≤ r := by simpa only [Real.norm_eq_abs] using hv
  have dx : ‖Real.exp (m * t) * x - Real.exp (m * t) * u‖ ≤ D := by
    simpa only [Real.norm_eq_abs, ← mul_sub] using hxu
  have dh : ‖Real.exp (μ * t) * h - Real.exp (μ * t) * v‖ ≤ D := by
    simpa only [Real.norm_eq_abs, ← mul_sub] using hhv
  have hμ := hgap.trans_le (min_le_left _ _)
  have b11 := monomial_difference_bound (m := m) (μ := μ) (t := t) (Y := Y)
    (w := m + ρ) (c := 3 * ρ) 1 1
    (by simpa only [pow_one, Real.norm_eq_abs] using
      CHMOPolynomial.product_difference_le nx nv dx dh)
    (by linarith only [hρ]) (by norm_num; linarith only [hμ]) hY0 hY
  have b12 := monomial_difference_bound (m := m) (μ := μ) (t := t) (Y := Y)
    (w := m + ρ) (c := 3 * ρ) 1 2
    (by simpa only [pow_one, Real.norm_eq_abs] using
      CHMOPolynomial.mul_square_difference_le nx nh nv dx dh)
    (by linarith only [hρ]) (by norm_num; linarith only [hμ, hρ]) hY0 hY
  simp only [pow_one] at b11 b12
  have htri : |(-4 * x * h + 2 * x * h ^ 2) - (-4 * u * v + 2 * u * v ^ 2)| ≤
      4 * |x * h - u * v| + 2 * |x * h ^ 2 - u * v ^ 2| := by
    calc
      _ = |(-4 : ℝ) * (x * h - u * v) + 2 * (x * h ^ 2 - u * v ^ 2)| := by
        congr 1; ring
      _ ≤ |(-4 : ℝ) * (x * h - u * v)| + |2 * (x * h ^ 2 - u * v ^ 2)| :=
        abs_add_le _ _
      _ = _ := by norm_num [abs_mul]
  calc
    _ ≤ Real.exp ((m + ρ) * t) *
        (4 * |x * h - u * v| + 2 * |x * h ^ 2 - u * v ^ 2|) :=
      mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = 4 * (Real.exp ((m + ρ) * t) * |x * h - u * v|) +
        2 * (Real.exp ((m + ρ) * t) * |x * h ^ 2 - u * v ^ 2|) := by ring
    _ ≤ 4 * (2 * r * D * Real.exp (-(3 * ρ) * Y)) +
        2 * (3 * r ^ 2 * D * Real.exp (-(3 * ρ) * Y)) :=
      add_le_add (mul_le_mul_of_nonneg_left b11 (by norm_num))
        (mul_le_mul_of_nonneg_left b12 (by norm_num))
    _ = _ := by ring

/-- Scalar polynomial differences have a uniform constant for `0≤β≤4`. -/
theorem scalar_difference_of_scaled {m μ ρ β t Y x h u v r D : ℝ}
    (hx : |Real.exp (m * t) * x| ≤ r) (hu : |Real.exp (m * t) * u| ≤ r)
    (hh : |Real.exp (μ * t) * h| ≤ r) (hv : |Real.exp (μ * t) * v| ≤ r)
    (hxu : |Real.exp (m * t) * (x - u)| ≤ D)
    (hhv : |Real.exp (μ * t) * (h - v)| ≤ D) (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hρ : 0 < ρ) (hgap : 4 * ρ < min μ (2 * m - μ))
    (hY0 : 0 ≤ Y) (hY : Y ≤ t) :
    Real.exp ((μ + ρ) * t) *
      |(x ^ 2 - x ^ 2 * h + 3 * β * h ^ 2 - β * h ^ 3) -
        (u ^ 2 - u ^ 2 * v + 3 * β * v ^ 2 - β * v ^ 3)| ≤
      (26 * r + 15 * r ^ 2) * D * Real.exp (-(3 * ρ) * Y) := by
  have nx : ‖Real.exp (m * t) * x‖ ≤ r := by simpa only [Real.norm_eq_abs] using hx
  have nu : ‖Real.exp (m * t) * u‖ ≤ r := by simpa only [Real.norm_eq_abs] using hu
  have nh : ‖Real.exp (μ * t) * h‖ ≤ r := by simpa only [Real.norm_eq_abs] using hh
  have nv : ‖Real.exp (μ * t) * v‖ ≤ r := by simpa only [Real.norm_eq_abs] using hv
  have dx : ‖Real.exp (m * t) * x - Real.exp (m * t) * u‖ ≤ D := by
    simpa only [Real.norm_eq_abs, ← mul_sub] using hxu
  have dh : ‖Real.exp (μ * t) * h - Real.exp (μ * t) * v‖ ≤ D := by
    simpa only [Real.norm_eq_abs, ← mul_sub] using hhv
  have hμ := hgap.trans_le (min_le_left _ _)
  have hmμ := hgap.trans_le (min_le_right _ _)
  have b20 := monomial_difference_bound (m := m) (μ := μ) (t := t) (Y := Y)
    (x := x) (h := h) (u := u) (v := v) (w := μ + ρ) (c := 3 * ρ) 2 0
    (by simpa only [pow_zero, mul_one, Real.norm_eq_abs] using
      CHMOPolynomial.square_difference_le nx nu dx)
    (by linarith only [hρ]) (by norm_num; linarith only [hmμ]) hY0 hY
  have b21 := monomial_difference_bound (m := m) (μ := μ) (t := t) (Y := Y)
    (x := x) (h := h) (u := u) (v := v) (w := μ + ρ) (c := 3 * ρ) 2 1
    (by simpa only [pow_one, Real.norm_eq_abs] using
      CHMOPolynomial.square_mul_difference_le nx nh nu dx dh)
    (by linarith only [hρ]) (by norm_num; linarith only [hmμ, hμ, hρ]) hY0 hY
  have b02 := monomial_difference_bound (m := m) (μ := μ) (t := t) (Y := Y)
    (x := x) (h := h) (u := u) (v := v) (w := μ + ρ) (c := 3 * ρ) 0 2
    (by simpa only [pow_zero, one_mul, Real.norm_eq_abs] using
      CHMOPolynomial.square_difference_le nh nv dh)
    (by linarith only [hρ]) (by norm_num; linarith only [hμ]) hY0 hY
  have b03 := monomial_difference_bound (m := m) (μ := μ) (t := t) (Y := Y)
    (x := x) (h := h) (u := u) (v := v) (w := μ + ρ) (c := 3 * ρ) 0 3
    (by simpa only [pow_zero, one_mul, Real.norm_eq_abs] using
      CHMOPolynomial.cube_difference_le nh nv dh)
    (by linarith only [hρ]) (by norm_num; linarith only [hμ, hρ]) hY0 hY
  simp only [pow_zero, pow_one, mul_one, one_mul] at b20 b21 b02 b03
  have hβ3 : 3 * β ≤ 12 := by linarith only [hβ4]
  have htri : |(x ^ 2 - x ^ 2 * h + 3 * β * h ^ 2 - β * h ^ 3) -
      (u ^ 2 - u ^ 2 * v + 3 * β * v ^ 2 - β * v ^ 3)| ≤
      |x ^ 2 - u ^ 2| + |x ^ 2 * h - u ^ 2 * v| +
        12 * |h ^ 2 - v ^ 2| + 4 * |h ^ 3 - v ^ 3| := by
    calc
      _ = |(x ^ 2 - u ^ 2) - (x ^ 2 * h - u ^ 2 * v) +
          3 * β * (h ^ 2 - v ^ 2) - β * (h ^ 3 - v ^ 3)| := by congr 1; ring
      _ ≤ (|x ^ 2 - u ^ 2| + |x ^ 2 * h - u ^ 2 * v|) +
          |3 * β * (h ^ 2 - v ^ 2)| + |β * (h ^ 3 - v ^ 3)| :=
        (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ = (|x ^ 2 - u ^ 2| + |x ^ 2 * h - u ^ 2 * v|) +
          3 * β * |h ^ 2 - v ^ 2| + β * |h ^ 3 - v ^ 3| := by
        norm_num [abs_mul, abs_of_nonneg hβ]
      _ ≤ _ := add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hβ3 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right hβ4 (abs_nonneg _))
  calc
    _ ≤ Real.exp ((μ + ρ) * t) * (|x ^ 2 - u ^ 2| + |x ^ 2 * h - u ^ 2 * v| +
        12 * |h ^ 2 - v ^ 2| + 4 * |h ^ 3 - v ^ 3|) :=
      mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = Real.exp ((μ + ρ) * t) * |x ^ 2 - u ^ 2| +
        Real.exp ((μ + ρ) * t) * |x ^ 2 * h - u ^ 2 * v| +
        12 * (Real.exp ((μ + ρ) * t) * |h ^ 2 - v ^ 2|) +
        4 * (Real.exp ((μ + ρ) * t) * |h ^ 3 - v ^ 3|) := by ring
    _ ≤ 2 * r * D * Real.exp (-(3 * ρ) * Y) +
        3 * r ^ 2 * D * Real.exp (-(3 * ρ) * Y) +
        12 * (2 * r * D * Real.exp (-(3 * ρ) * Y)) +
        4 * (3 * r ^ 2 * D * Real.exp (-(3 * ρ) * Y)) :=
      add_le_add (add_le_add (add_le_add b20 b21)
        (mul_le_mul_of_nonneg_left b02 (by norm_num)))
        (mul_le_mul_of_nonneg_left b03 (by norm_num))
    _ = _ := by ring

/-- Pointwise polynomial differences on the actual radius-`r` closed ball. -/
theorem source_difference_bounds (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ))
    {r : ℝ} (z w : ExteriorC2Space β Y)
    (hz : z ∈ Metric.closedBall 0 r) (hw : w ∈ Metric.closedBall 0 r)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ)))) (t : Ici (Y : ℝ)) :
    let m := Real.sqrt 2
    let μ := Real.sqrt (2 * (β : ℝ))
    let G := PairedHalfLineC2.fieldG z 0 t
    let H := PairedHalfLineC2.fieldH z 0 t
    let U := PairedHalfLineC2.fieldG w 0 t
    let V := PairedHalfLineC2.fieldH w 0 t
    Real.exp ((m + ρ) * (t : ℝ)) *
        |(-4 * G * H + 2 * G * H ^ 2) - (-4 * U * V + 2 * U * V ^ 2)| ≤
      (8 * r + 6 * r ^ 2) * ‖z - w‖ * Real.exp (-(3 * ρ) * (Y : ℝ)) ∧
    Real.exp ((μ + ρ) * (t : ℝ)) *
      |(G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3) -
        (U ^ 2 - U ^ 2 * V + 3 * (β : ℝ) * V ^ 2 - (β : ℝ) * V ^ 3)| ≤
      (26 * r + 15 * r ^ 2) * ‖z - w‖ * Real.exp (-(3 * ρ) * (Y : ℝ)) := by
  have hzN : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hwN : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
  obtain ⟨gx, hx⟩ := scaled_fields_le_norm z 0 t
  obtain ⟨gu, hv⟩ := scaled_fields_le_norm w 0 t
  obtain ⟨dx, dh⟩ := scaled_field_differences_le_norm z w 0 t
  exact ⟨magnetic_difference_of_scaled (gx.trans hzN) (hx.trans hzN) (hv.trans hwN)
    dx dh hρ hgap Y.property.le t.property,
    scalar_difference_of_scaled (gx.trans hzN) (gu.trans hwN) (hx.trans hzN) (hv.trans hwN)
      dx dh β.property.1.le β.property.2.le hρ hgap Y.property.le t.property⟩

/-- The same `ρ(J)` and constants control all source inputs and all cutoffs. -/
theorem source_bounds_uniform_on (J : Set (Ioo (0 : ℝ) 4)) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))))
    (β : Ioo (0 : ℝ) 4) (hβ : β ∈ J) (Y : Ioi (0 : ℝ))
    (z : ExteriorC2Space β Y) (t : Ici (Y : ℝ)) :
    let m := Real.sqrt 2
    let μ := Real.sqrt (2 * (β : ℝ))
    let G := PairedHalfLineC2.fieldG z 0 t
    let H := PairedHalfLineC2.fieldH z 0 t
    0 < 3 * ρ ∧
    Real.exp ((m + ρ) * (t : ℝ)) * |-4 * G * H + 2 * G * H ^ 2| ≤
      (4 * ‖z‖ ^ 2 + 2 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) ∧
    Real.exp ((μ + ρ) * (t : ℝ)) *
        |G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3| ≤
      (13 * ‖z‖ ^ 2 + 5 * ‖z‖ ^ 3) * Real.exp (-(3 * ρ) * (Y : ℝ)) := by
  exact source_bounds_uniform β Y z hρ
    (RadialExterior.exterior_bessel_gap_pointwise J hgap β hβ) t

/-- The common parameter-set gap also controls every radius-ball difference. -/
theorem source_difference_bounds_on (J : Set (Ioo (0 : ℝ) 4)) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))))
    (β : Ioo (0 : ℝ) 4) (hβ : β ∈ J) (Y : Ioi (0 : ℝ))
    {r : ℝ} (z w : ExteriorC2Space β Y)
    (hz : z ∈ Metric.closedBall 0 r) (hw : w ∈ Metric.closedBall 0 r)
    (t : Ici (Y : ℝ)) :
    let m := Real.sqrt 2
    let μ := Real.sqrt (2 * (β : ℝ))
    let G := PairedHalfLineC2.fieldG z 0 t
    let H := PairedHalfLineC2.fieldH z 0 t
    let U := PairedHalfLineC2.fieldG w 0 t
    let V := PairedHalfLineC2.fieldH w 0 t
    Real.exp ((m + ρ) * (t : ℝ)) *
        |(-4 * G * H + 2 * G * H ^ 2) - (-4 * U * V + 2 * U * V ^ 2)| ≤
      (8 * r + 6 * r ^ 2) * ‖z - w‖ * Real.exp (-(3 * ρ) * (Y : ℝ)) ∧
    Real.exp ((μ + ρ) * (t : ℝ)) *
      |(G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3) -
        (U ^ 2 - U ^ 2 * V + 3 * (β : ℝ) * V ^ 2 - (β : ℝ) * V ^ 3)| ≤
      (26 * r + 15 * r ^ 2) * ‖z - w‖ * Real.exp (-(3 * ρ) * (Y : ℝ)) := by
  exact source_difference_bounds β Y z w hz hw hρ
    (RadialExterior.exterior_bessel_gap_pointwise J hgap β hβ) t

end GiantVortex.ExteriorPolynomial
end
