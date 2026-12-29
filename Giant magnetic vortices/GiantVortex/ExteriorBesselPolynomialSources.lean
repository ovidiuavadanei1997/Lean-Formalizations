module

public import GiantVortex.ExteriorC2Space
public import GiantVortex.CHMOPolynomialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pointwise polynomial forcing estimates for the exterior construction.
No integral operator or fixed-point estimate is assumed. -/

noncomputable section
public section
open Set
namespace GiantVortex.ExteriorPolynomial

/-- Exact independent-rate rescaling of a two-variable monomial. -/
theorem scaled_monomial (m μ t x h : ℝ) (k l : ℕ) :
    Real.exp (((k : ℝ) * m + (l : ℝ) * μ) * t) * (x ^ k * h ^ l) =
      (Real.exp (m * t) * x) ^ k * (Real.exp (μ * t) * h) ^ l := by
  rw [add_mul, Real.exp_add, mul_assoc (k : ℝ), mul_assoc (l : ℝ),
    Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow]
  ring

/-- Restore a weighted estimate and move its nonnegative decay gap to the cutoff. -/
theorem restore_bound {a w t Y v A : ℝ}
    (h : |Real.exp (a * t) * v| ≤ A) (hwa : w ≤ a) (hY : Y ≤ t) :
    Real.exp (w * t) * |v| ≤ A * Real.exp (-(a - w) * Y) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h
  calc
    Real.exp (w * t) * |v| =
        Real.exp (-(a - w) * t) * |Real.exp (a * t) * v| := by
      rw [abs_mul, Real.abs_exp, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(a - w) * t) * A :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp (-(a - w) * Y) * A :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hY (neg_nonpos.mpr (sub_nonneg.mpr hwa)))) hA
    _ = _ := mul_comm _ _

private theorem monomial_bound {m μ t Y x h M w : ℝ} (k l : ℕ)
    (hx : |Real.exp (m * t) * x| ≤ M)
    (hh : |Real.exp (μ * t) * h| ≤ M)
    (hw : w ≤ (k : ℝ) * m + (l : ℝ) * μ) (hY : Y ≤ t) :
    Real.exp (w * t) * |x ^ k * h ^ l| ≤
      M ^ (k + l) * Real.exp (-((k : ℝ) * m + (l : ℝ) * μ - w) * Y) := by
  apply restore_bound (a := (k : ℝ) * m + (l : ℝ) * μ) _ hw hY
  rw [scaled_monomial, abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx k)
    (pow_le_pow_left₀ (abs_nonneg _) hh l) (pow_nonneg (abs_nonneg _) _)
    (pow_nonneg ((abs_nonneg _).trans hx) _)

private theorem scaled_abs_le {a t x M : ℝ}
    (h : |x| ≤ M * Real.exp (-a * t)) : |Real.exp (a * t) * x| ≤ M := by
  rw [abs_mul, Real.abs_exp]
  calc
    Real.exp (a * t) * |x| ≤ Real.exp (a * t) * (M * Real.exp (-a * t)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = M := by
      rw [mul_left_comm, ← Real.exp_add]
      simp only [← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, mul_one]

/-- The two scaled fields are controlled by the genuine paired norm. -/
theorem scaled_fields_le_norm {Y m μ : ℝ}
    (z : PairedHalfLineC2.Jet Y (PairedHalfLineC2.expWeight Y m)
      (PairedHalfLineC2.expWeight Y μ)) (j : Fin 3) (t : Ici Y) :
    |Real.exp (m * (t : ℝ)) * PairedHalfLineC2.fieldG z j t| ≤ ‖z‖ ∧
      |Real.exp (μ * (t : ℝ)) * PairedHalfLineC2.fieldH z j t| ≤ ‖z‖ :=
  ⟨scaled_abs_le (PairedHalfLineC2.fieldG_abs_le_exp z j t),
    scaled_abs_le (PairedHalfLineC2.fieldH_abs_le_exp z j t)⟩

private theorem fieldG_sub {Y m μ : ℝ}
    (z w : PairedHalfLineC2.Jet Y (PairedHalfLineC2.expWeight Y m)
      (PairedHalfLineC2.expWeight Y μ)) (j : Fin 3) (t : Ici Y) :
    PairedHalfLineC2.fieldG (z - w) j t =
      PairedHalfLineC2.fieldG z j t - PairedHalfLineC2.fieldG w j t := by
  change PairedHalfLineC2.expWeight Y m t *
    ((z.val j t).fst - (w.val j t).fst) = _
  rw [PairedHalfLineC2.fieldG_apply, PairedHalfLineC2.fieldG_apply, mul_sub]

private theorem fieldH_sub {Y m μ : ℝ}
    (z w : PairedHalfLineC2.Jet Y (PairedHalfLineC2.expWeight Y m)
      (PairedHalfLineC2.expWeight Y μ)) (j : Fin 3) (t : Ici Y) :
    PairedHalfLineC2.fieldH (z - w) j t =
      PairedHalfLineC2.fieldH z j t - PairedHalfLineC2.fieldH w j t := by
  change PairedHalfLineC2.expWeight Y μ t *
    ((z.val j t).snd - (w.val j t).snd) = _
  rw [PairedHalfLineC2.fieldH_apply, PairedHalfLineC2.fieldH_apply, mul_sub]

/-- Component differences use the actual norm of the difference jet. -/
theorem scaled_field_differences_le_norm {Y m μ : ℝ}
    (z w : PairedHalfLineC2.Jet Y (PairedHalfLineC2.expWeight Y m)
      (PairedHalfLineC2.expWeight Y μ)) (j : Fin 3) (t : Ici Y) :
    |Real.exp (m * (t : ℝ)) * (PairedHalfLineC2.fieldG z j t -
      PairedHalfLineC2.fieldG w j t)| ≤ ‖z - w‖ ∧
    |Real.exp (μ * (t : ℝ)) * (PairedHalfLineC2.fieldH z j t -
      PairedHalfLineC2.fieldH w j t)| ≤ ‖z - w‖ := by
  simpa only [fieldG_sub, fieldH_sub] using scaled_fields_le_norm (z - w) j t

/-- The two printed magnetic forcing exponents, before specialization to jets. -/
theorem magnetic_bound_of_scaled {m μ ρ t Y x h M : ℝ}
    (hx : |Real.exp (m * t) * x| ≤ M)
    (hh : |Real.exp (μ * t) * h| ≤ M)
    (hμ : ρ ≤ μ) (h2μ : ρ ≤ 2 * μ) (hY : Y ≤ t) :
    Real.exp ((m + ρ) * t) * |-4 * x * h + 2 * x * h ^ 2| ≤
      4 * M ^ 2 * Real.exp (-(μ - ρ) * Y) +
        2 * M ^ 3 * Real.exp (-(2 * μ - ρ) * Y) := by
  have h11 := monomial_bound (m := m) (μ := μ) (w := m + ρ) 1 1 hx hh
    (by simpa using add_le_add_left hμ m) hY
  have h12 := monomial_bound (m := m) (μ := μ) (w := m + ρ) 1 2 hx hh
    (by simpa using add_le_add_left h2μ m) hY
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one, Nat.reduceAdd] at h11 h12
  rw [show m + μ - (m + ρ) = μ - ρ by ring] at h11
  rw [show m + 2 * μ - (m + ρ) = 2 * μ - ρ by ring] at h12
  have htri : |-4 * x * h + 2 * x * h ^ 2| ≤
      4 * |x * h| + 2 * |x * h ^ 2| := by
    calc
      _ = |(-4 : ℝ) * (x * h) + 2 * (x * h ^ 2)| := by congr 1; ring
      _ ≤ |(-4 : ℝ) * (x * h)| + |2 * (x * h ^ 2)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]; norm_num
  calc
    _ ≤ Real.exp ((m + ρ) * t) * (4 * |x * h| + 2 * |x * h ^ 2|) :=
      mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = 4 * (Real.exp ((m + ρ) * t) * |x * h|) +
        2 * (Real.exp ((m + ρ) * t) * |x * h ^ 2|) := by ring
    _ ≤ 4 * (M ^ 2 * Real.exp (-(μ - ρ) * Y)) +
        2 * (M ^ 3 * Real.exp (-(2 * μ - ρ) * Y)) :=
      add_le_add (mul_le_mul_of_nonneg_left h11 (by norm_num))
        (mul_le_mul_of_nonneg_left h12 (by norm_num))
    _ = _ := by ring

/-- The four printed scalar forcing exponents, before specialization to jets. -/
theorem scalar_bound_of_scaled {m μ ρ β t Y x h M : ℝ}
    (hx : |Real.exp (m * t) * x| ≤ M)
    (hh : |Real.exp (μ * t) * h| ≤ M) (hβ : 0 ≤ β)
    (h20 : μ + ρ ≤ 2 * m) (h2m : ρ ≤ 2 * m)
    (hμ : ρ ≤ μ) (h2μ : ρ ≤ 2 * μ) (hY : Y ≤ t) :
    Real.exp ((μ + ρ) * t) * |x ^ 2 - x ^ 2 * h + 3 * β * h ^ 2 - β * h ^ 3| ≤
      M ^ 2 * (Real.exp (-(2 * m - μ - ρ) * Y) +
        3 * β * Real.exp (-(μ - ρ) * Y)) +
      M ^ 3 * (Real.exp (-(2 * m - ρ) * Y) +
        β * Real.exp (-(2 * μ - ρ) * Y)) := by
  have b20 := monomial_bound (m := m) (μ := μ) (w := μ + ρ) 2 0 hx hh
    (by simpa using h20) hY
  have b21 := monomial_bound (m := m) (μ := μ) (w := μ + ρ) 2 1 hx hh
    (by simpa [add_comm] using add_le_add_left h2m μ) hY
  have b02 := monomial_bound (m := m) (μ := μ) (w := μ + ρ) 0 2 hx hh
    (by norm_num; linarith only [hμ]) hY
  have b03 := monomial_bound (m := m) (μ := μ) (w := μ + ρ) 0 3 hx hh
    (by norm_num; linarith only [h2μ]) hY
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul,
    pow_zero, pow_one, mul_one, add_zero, zero_add, Nat.reduceAdd] at b20 b21 b02 b03
  rw [show 2 * m - (μ + ρ) = 2 * m - μ - ρ by ring] at b20
  rw [show 2 * m + μ - (μ + ρ) = 2 * m - ρ by ring] at b21
  rw [show 2 * μ - (μ + ρ) = μ - ρ by ring] at b02
  rw [show 3 * μ - (μ + ρ) = 2 * μ - ρ by ring] at b03
  have htri : |x ^ 2 - x ^ 2 * h + 3 * β * h ^ 2 - β * h ^ 3| ≤
      |x ^ 2| + |x ^ 2 * h| + 3 * β * |h ^ 2| + β * |h ^ 3| := by
    calc
      _ ≤ (|x ^ 2| + |x ^ 2 * h|) + |3 * β * h ^ 2| + |β * h ^ 3| :=
        (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ = _ := by norm_num [abs_mul, abs_of_nonneg hβ]
  calc
    _ ≤ Real.exp ((μ + ρ) * t) *
        (|x ^ 2| + |x ^ 2 * h| + 3 * β * |h ^ 2| + β * |h ^ 3|) :=
      mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    _ = Real.exp ((μ + ρ) * t) * |x ^ 2| +
        Real.exp ((μ + ρ) * t) * |x ^ 2 * h| +
        3 * β * (Real.exp ((μ + ρ) * t) * |h ^ 2|) +
        β * (Real.exp ((μ + ρ) * t) * |h ^ 3|) := by ring
    _ ≤ M ^ 2 * Real.exp (-(2 * m - μ - ρ) * Y) +
        M ^ 3 * Real.exp (-(2 * m - ρ) * Y) +
        3 * β * (M ^ 2 * Real.exp (-(μ - ρ) * Y)) +
        β * (M ^ 3 * Real.exp (-(2 * μ - ρ) * Y)) :=
      add_le_add (add_le_add (add_le_add b20 b21)
        (mul_le_mul_of_nonneg_left b02 (mul_nonneg (by norm_num) hβ)))
        (mul_le_mul_of_nonneg_left b03 hβ)
    _ = _ := by ring

/-- Literal normalization of the magnetic source for the source-space raw field. -/
theorem magnetic_raw_source_normalized (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z : ExteriorC2Space β Y)
    (t : Ici (Y : ℝ)) :
    (n : ℝ) / ((R : ℝ) + (t : ℝ)) *
      (-4 * exteriorMagneticRaw n hn R z t * PairedHalfLineC2.fieldH z 0 t +
        2 * exteriorMagneticRaw n hn R z t * (PairedHalfLineC2.fieldH z 0 t) ^ 2) =
      -4 * PairedHalfLineC2.fieldG z 0 t * PairedHalfLineC2.fieldH z 0 t +
        2 * PairedHalfLineC2.fieldG z 0 t * (PairedHalfLineC2.fieldH z 0 t) ^ 2 := by
  calc
    _ = -4 * ((n : ℝ) / ((R : ℝ) + (t : ℝ)) * exteriorMagneticRaw n hn R z t) *
        PairedHalfLineC2.fieldH z 0 t +
        2 * ((n : ℝ) / ((R : ℝ) + (t : ℝ)) * exteriorMagneticRaw n hn R z t) *
          (PairedHalfLineC2.fieldH z 0 t) ^ 2 := by ring
    _ = _ := by rw [exteriorMagneticRaw_normalized]

/-- The normalized raw quadratic is exactly the square of the magnetic field. -/
theorem scalar_raw_square_normalized (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ))
    {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)} (z : ExteriorC2Space β Y)
    (t : Ici (Y : ℝ)) :
    (n : ℝ) ^ 2 / ((R : ℝ) + (t : ℝ)) ^ 2 * (exteriorMagneticRaw n hn R z t) ^ 2 =
      (PairedHalfLineC2.fieldG z 0 t) ^ 2 := by
  rw [← div_pow, ← mul_pow, exteriorMagneticRaw_normalized]

/-- The actual source-space inputs satisfy the two manuscript forcing bounds.
The pointwise spectral gap is produced from the common parameter-set gap. -/
theorem source_bounds (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ))
    (z : ExteriorC2Space β Y) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ)))) (t : Ici (Y : ℝ)) :
    let m := Real.sqrt 2
    let μ := Real.sqrt (2 * (β : ℝ))
    let G := PairedHalfLineC2.fieldG z 0 t
    let H := PairedHalfLineC2.fieldH z 0 t
    Real.exp ((m + ρ) * (t : ℝ)) * |-4 * G * H + 2 * G * H ^ 2| ≤
      4 * ‖z‖ ^ 2 * Real.exp (-(μ - ρ) * (Y : ℝ)) +
        2 * ‖z‖ ^ 3 * Real.exp (-(2 * μ - ρ) * (Y : ℝ)) ∧
    Real.exp ((μ + ρ) * (t : ℝ)) *
        |G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3| ≤
      ‖z‖ ^ 2 * (Real.exp (-(2 * m - μ - ρ) * (Y : ℝ)) +
        3 * (β : ℝ) * Real.exp (-(μ - ρ) * (Y : ℝ))) +
      ‖z‖ ^ 3 * (Real.exp (-(2 * m - ρ) * (Y : ℝ)) +
        (β : ℝ) * Real.exp (-(2 * μ - ρ) * (Y : ℝ))) := by
  have hμ := hgap.trans_le (min_le_left _ _)
  have hmμ := hgap.trans_le (min_le_right _ _)
  obtain ⟨hx, hh⟩ := scaled_fields_le_norm z 0 t
  constructor
  · exact magnetic_bound_of_scaled hx hh (by linarith only [hμ, hρ])
      (by linarith only [hμ, hρ]) t.property
  · exact scalar_bound_of_scaled hx hh β.property.1.le
      (by linarith only [hmμ, hρ]) (by linarith only [hmμ, hμ, hρ])
      (by linarith only [hμ, hρ]) (by linarith only [hμ, hρ]) t.property

/-- A single positive margin lies below all four forcing gaps. -/
theorem spectral_margin {m μ ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < min μ (2 * m - μ)) :
    0 < 3 * ρ ∧ 3 * ρ ≤ μ - ρ ∧ 3 * ρ ≤ 2 * μ - ρ ∧
      3 * ρ ≤ 2 * m - μ - ρ ∧ 3 * ρ ≤ 2 * m - ρ := by
  have hμ := hgap.trans_le (min_le_left _ _)
  have hmμ := hgap.trans_le (min_le_right _ _)
  exact ⟨by linarith only [hρ], by linarith only [hμ],
    by linarith only [hμ, hρ], by linarith only [hmμ],
    by linarith only [hμ, hmμ, hρ]⟩

/-- Larger nonnegative decay gaps give smaller exponentials at a nonnegative cutoff. -/
theorem cutoff_decay_mono {c d Y : ℝ} (hY : 0 ≤ Y) (hcd : c ≤ d) :
    Real.exp (-d * Y) ≤ Real.exp (-c * Y) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcd) hY)

/-- Common forcing constants are independent of the input, cutoff and coupling.
The shared margin is `3ρ`, chosen once from the parameter-set spectral gap. -/
theorem source_bounds_uniform (β : Ioo (0 : ℝ) 4) (Y : Ioi (0 : ℝ))
    (z : ExteriorC2Space β Y) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ)))) (t : Ici (Y : ℝ)) :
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
  obtain ⟨hc, h1, h2, h3, h4⟩ := spectral_margin hρ hgap
  have e1 := cutoff_decay_mono Y.property.le h1
  have e2 := cutoff_decay_mono Y.property.le h2
  have e3 := cutoff_decay_mono Y.property.le h3
  have e4 := cutoff_decay_mono Y.property.le h4
  obtain ⟨ha, hb⟩ := source_bounds β Y z hρ hgap t
  refine ⟨hc, ha.trans ?_, hb.trans ?_⟩
  · calc
      _ ≤ 4 * ‖z‖ ^ 2 * Real.exp (-(3 * ρ) * (Y : ℝ)) +
          2 * ‖z‖ ^ 3 * Real.exp (-(3 * ρ) * (Y : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1
          (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left e2
            (mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg _) _)))
      _ = _ := by ring
  · have hβ3 : 3 * (β : ℝ) ≤ 12 := by linarith only [β.property.2]
    have heβ3 : 3 * (β : ℝ) * Real.exp (-(Real.sqrt (2 * (β : ℝ)) - ρ) * (Y : ℝ)) ≤
        12 * Real.exp (-(3 * ρ) * (Y : ℝ)) :=
      (mul_le_mul_of_nonneg_left e1 (mul_nonneg (by norm_num) β.property.1.le)).trans
        (mul_le_mul_of_nonneg_right hβ3 (Real.exp_pos _).le)
    have heβ : (β : ℝ) * Real.exp (-(2 * Real.sqrt (2 * (β : ℝ)) - ρ) * (Y : ℝ)) ≤
        4 * Real.exp (-(3 * ρ) * (Y : ℝ)) :=
      (mul_le_mul_of_nonneg_left e2 β.property.1.le).trans
        (mul_le_mul_of_nonneg_right β.property.2.le (Real.exp_pos _).le)
    have hquad := add_le_add e3 heβ3
    have hcubic := add_le_add e4 heβ
    calc
      _ ≤ ‖z‖ ^ 2 * (Real.exp (-(3 * ρ) * (Y : ℝ)) +
            12 * Real.exp (-(3 * ρ) * (Y : ℝ))) +
          ‖z‖ ^ 3 * (Real.exp (-(3 * ρ) * (Y : ℝ)) +
            4 * Real.exp (-(3 * ρ) * (Y : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hquad (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hcubic (pow_nonneg (norm_nonneg _) _))
      _ = _ := by ring

end GiantVortex.ExteriorPolynomial
end
