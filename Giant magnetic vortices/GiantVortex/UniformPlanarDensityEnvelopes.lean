module

public import GiantVortex.UniformPlanarBaseEnvelopes
public import GiantVortex.PlanarEnergyBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace GiantVortex.UniformPlanarDensity

open PlanarEnergyLocal PlanarEnergyBounds

theorem compact_density_envelopes (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ β ∈ J,
      (∀ y : ℝ, y ≤ -1 →
        |densityH (β : ℝ) ((interfaceOrbit β).1 y)
            (deriv (interfaceOrbit β).1 y) - (β : ℝ) / 2| +
        |densityJ (β : ℝ) ((interfaceOrbit β).1 y)
            ((interfaceOrbit β).2 y) - (β : ℝ) / 2| +
        |densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
            (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y) -
            (β : ℝ)| ≤ B * Real.exp (-c * y ^ 2)) ∧
      (∀ y : ℝ, 1 ≤ y →
        |densityH (β : ℝ) ((interfaceOrbit β).1 y)
            (deriv (interfaceOrbit β).1 y)| +
        |densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)| +
        |densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
            (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)| ≤
          B * Real.exp (-c * y)) := by
  obtain ⟨c, A, hc, hA, hbase⟩ := compact_base_envelopes J hJ
  let BL : ℝ := 5 * A ^ 2 + 3 * ((3 / 2 : ℝ) * A ^ 2 + 2 * A)
  let BR : ℝ := 14 * A ^ 2
  have hBL : 0 < BL := by dsimp only [BL]; positivity
  have hBR : 0 < BR := by dsimp only [BR]; positivity
  refine ⟨c, BL + BR, hc, add_pos hBL hBR, ?_⟩
  intro β hβ
  have hb : 0 ≤ (β : ℝ) := β.property.1.le
  have hb4 : (β : ℝ) ≤ 4 := β.property.2.le
  have hroot : Real.sqrt (β : ℝ) ≤ 2 := by
    nlinarith only [Real.sq_sqrt hb, Real.sqrt_nonneg (β : ℝ), hb4]
  constructor
  · intro y hy
    let E : ℝ := Real.exp (-c * y ^ 2)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hEone : E ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg y))
    have hsum := (hbase β hβ).1 y hy
    rw [canonical_affine_derivative β y] at hsum
    have hf : |(interfaceOrbit β).1 y| ≤ A * E := by
      dsimp only [E]
      linarith only [hsum, abs_nonneg (deriv (interfaceOrbit β).1 y),
        abs_nonneg ((interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y),
        abs_nonneg (deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ))]
    have hp : |deriv (interfaceOrbit β).1 y| ≤ A * E := by
      dsimp only [E]
      linarith only [hsum, abs_nonneg ((interfaceOrbit β).1 y),
        abs_nonneg ((interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y),
        abs_nonneg (deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ))]
    have hq : |deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ)| ≤ A * E := by
      dsimp only [E]
      linarith only [hsum, abs_nonneg ((interfaceOrbit β).1 y),
        abs_nonneg (deriv (interfaceOrbit β).1 y),
        abs_nonneg ((interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y)]
    have hsign := (interfaceOrbit_characterization β).2.1 y
    have hf1 : ((interfaceOrbit β).1 y) ^ 2 ≤ 1 := by
      have hprod := mul_nonneg hsign.1.le (sub_nonneg.mpr hsign.2.1.le)
      nlinarith only [hsign.1, hsign.2.1, hprod]
    have hh := h_left_bound hb hf1 hA.le hE hEone hf hp
    have hj := j_left_bound hb ((interfaceOrbit_characterization β).2.2 y)
      hA.le hE hEone hp hq
    have hHcoeff : (1 + (β : ℝ)) * A ^ 2 ≤ 5 * A ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hb4]) (sq_nonneg A)
    have hJcoeff : (3 / 2 : ℝ) * A ^ 2 + Real.sqrt (β : ℝ) * A ≤
        (3 / 2 : ℝ) * A ^ 2 + 2 * A := by
      linarith only [mul_le_mul_of_nonneg_right hroot hA.le]
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hHcoeff hE)
    have hj' := hj.trans (mul_le_mul_of_nonneg_right hJcoeff hE)
    have he : |densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
        (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y) - (β : ℝ)| =
        2 * |densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) - (β : ℝ) / 2| := by
      rw [canonical_energy_twice_j β y]
      rw [show 2 * densityJ (β : ℝ) ((interfaceOrbit β).1 y)
        ((interfaceOrbit β).2 y) - (β : ℝ) =
        2 * (densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) - (β : ℝ) / 2) by ring, abs_mul]
      norm_num
    rw [he]
    change _ ≤ (BL + BR) * E
    have hBLle : BL ≤ BL + BR := le_add_of_nonneg_right hBR.le
    have hcoeff := mul_le_mul_of_nonneg_right hBLle hE
    dsimp only [BL] at hcoeff ⊢
    nlinarith only [hh', hj', hcoeff]
  · intro y hy
    let E : ℝ := Real.exp (-c * y)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hEone : E ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (le_trans (by norm_num) hy))
    have hsum := (hbase β hβ).2 y hy
    have hf : |1 - (interfaceOrbit β).1 y| ≤ A * E := by
      dsimp only [E]
      linarith only [hsum, abs_nonneg ((interfaceOrbit β).2 y),
        abs_nonneg (deriv (interfaceOrbit β).1 y),
        abs_nonneg (deriv (interfaceOrbit β).2 y)]
    have hp : |deriv (interfaceOrbit β).1 y| ≤ A * E := by
      dsimp only [E]
      linarith only [hsum, abs_nonneg (1 - (interfaceOrbit β).1 y),
        abs_nonneg ((interfaceOrbit β).2 y), abs_nonneg (deriv (interfaceOrbit β).2 y)]
    have hq : |deriv (interfaceOrbit β).2 y| ≤ A * E := by
      dsimp only [E]
      linarith only [hsum, abs_nonneg (1 - (interfaceOrbit β).1 y),
        abs_nonneg ((interfaceOrbit β).2 y), abs_nonneg (deriv (interfaceOrbit β).1 y)]
    have hsign := (interfaceOrbit_characterization β).2.1 y
    have hh := h_right_bound hb hsign.1.le hsign.2.1.le hA.le hE hEone hf hp
    have hj := j_right_bound ((interfaceOrbit_characterization β).2.2 y)
      hA.le hE hEone hp hq
    have hHcoeff : (1 + 2 * (β : ℝ)) * A ^ 2 ≤ 9 * A ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hb4]) (sq_nonneg A)
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hHcoeff hE)
    have he : |densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
        (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)| =
        2 * |densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)| := by
      rw [canonical_energy_twice_j β y, abs_mul]
      norm_num
    rw [he]
    change _ ≤ (BL + BR) * E
    have hBRle : BR ≤ BL + BR := le_add_of_nonneg_left hBL.le
    have hcoeff := mul_le_mul_of_nonneg_right hBRle hE
    have hA2E : 0 ≤ A ^ 2 * E := mul_nonneg (sq_nonneg A) hE
    dsimp only [BR] at hcoeff ⊢
    nlinarith only [hh', hj, hcoeff, hA2E]

end GiantVortex.UniformPlanarDensity

end
