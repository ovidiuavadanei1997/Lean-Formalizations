module

public import GiantVortex.PlanarEnergyLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace GiantVortex.PlanarEnergyBounds

open PlanarEnergyLocal

theorem square_le_envelope {u A E : ℝ} (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hEone : E ≤ 1) (hu : |u| ≤ A * E) :
    u ^ 2 ≤ A ^ 2 * E := by
  have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hE2 : E ^ 2 ≤ E := by nlinarith only [hE, hEone]
  have hs' : u ^ 2 ≤ A ^ 2 * E ^ 2 := by
    simpa only [sq_abs, mul_pow] using hs
  exact hs'.trans (mul_le_mul_of_nonneg_left hE2 (sq_nonneg A))

theorem h_left_bound {b f p A E : ℝ} (hb : 0 ≤ b) (hf : f ^ 2 ≤ 1)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hEone : E ≤ 1)
    (hfb : |f| ≤ A * E) (hpb : |p| ≤ A * E) :
    |densityH b f p - b / 2| ≤ (1 + b) * A ^ 2 * E := by
  have hf2 := square_le_envelope hA hE hEone hfb
  have hp2 := square_le_envelope hA hE hEone hpb
  have hf4 : f ^ 4 ≤ f ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg f) (sub_nonneg.mpr hf)]
  have hb4 := mul_le_mul_of_nonneg_left hf4 hb
  have hbf := mul_le_mul_of_nonneg_left hf2 hb
  rw [h_left_polynomial]
  apply abs_le.mpr
  constructor <;> nlinarith only [hp2, hbf, hb4, sq_nonneg p,
    mul_nonneg hb (sq_nonneg f), mul_nonneg hb (sq_nonneg (f ^ 2))]

theorem j_left_bound {b f g p q A E : ℝ} (hb : 0 ≤ b)
    (hham : p ^ 2 + (1 / 2 : ℝ) * q ^ 2 = densityJ b f g)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hEone : E ≤ 1)
    (hpb : |p| ≤ A * E) (hqb : |q + Real.sqrt b| ≤ A * E) :
    |densityJ b f g - b / 2| ≤
      ((3 / 2 : ℝ) * A ^ 2 + Real.sqrt b * A) * E := by
  have hp2 := square_le_envelope hA hE hEone hpb
  have hq2 := square_le_envelope hA hE hEone hqb
  have hqroot := mul_le_mul_of_nonneg_left hqb (Real.sqrt_nonneg b)
  have hqlo := (neg_abs_le (q + Real.sqrt b))
  have hqhi := (le_abs_self (q + Real.sqrt b))
  have hqlo' := mul_le_mul_of_nonneg_left hqlo (Real.sqrt_nonneg b)
  have hqhi' := mul_le_mul_of_nonneg_left hqhi (Real.sqrt_nonneg b)
  rw [j_left_polynomial b f g p q hb hham]
  apply abs_le.mpr
  constructor <;> nlinarith only [hp2, hq2, hqroot, hqlo', hqhi',
    sq_nonneg p, sq_nonneg (q + Real.sqrt b)]

theorem h_right_bound {b f p A E : ℝ} (hb : 0 ≤ b)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hEone : E ≤ 1)
    (hfb : |1 - f| ≤ A * E) (hpb : |p| ≤ A * E) :
    |densityH b f p| ≤ (1 + 2 * b) * A ^ 2 * E := by
  have hp2 := square_le_envelope hA hE hEone hpb
  have hf2 := square_le_envelope hA hE hEone hfb
  have hfprod : 0 ≤ f * (1 - f) := mul_nonneg hf0 (sub_nonneg.mpr hf1)
  have hfplus : (1 + f) ^ 2 ≤ 4 := by nlinarith only [hf0, hf1, hfprod]
  have hprod := mul_le_mul_of_nonneg_right hfplus (sq_nonneg (1 - f))
  have hpotential : (1 - f ^ 2) ^ 2 ≤ 4 * A ^ 2 * E := by
    calc
      (1 - f ^ 2) ^ 2 = (1 + f) ^ 2 * (1 - f) ^ 2 := by ring
      _ ≤ 4 * (1 - f) ^ 2 := hprod
      _ ≤ 4 * (A ^ 2 * E) := mul_le_mul_of_nonneg_left hf2 (by norm_num)
      _ = _ := by ring
  have hbpotential := mul_le_mul_of_nonneg_left hpotential hb
  have hh0 : 0 ≤ densityH b f p := by
    dsimp only [densityH]
    positivity
  rw [abs_of_nonneg hh0]
  dsimp only [densityH]
  nlinarith only [hp2, hbpotential]

theorem j_right_bound {b f g p q A E : ℝ}
    (hham : p ^ 2 + (1 / 2 : ℝ) * q ^ 2 = densityJ b f g)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hEone : E ≤ 1)
    (hpb : |p| ≤ A * E) (hqb : |q| ≤ A * E) :
    |densityJ b f g| ≤ (3 / 2 : ℝ) * A ^ 2 * E := by
  have hp2 := square_le_envelope hA hE hEone hpb
  have hq2 := square_le_envelope hA hE hEone hqb
  rw [← hham, abs_of_nonneg (by positivity :
    0 ≤ p ^ 2 + (1 / 2 : ℝ) * q ^ 2)]
  nlinarith only [hp2, hq2]

theorem canonical_left_density_envelope (β : Set.Ioo (0 : ℝ) 4) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ y : ℝ, y ≤ -1 →
      |densityH (β : ℝ) ((interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).1 y) - (β : ℝ) / 2| +
      |densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) - (β : ℝ) / 2| +
      |densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
          (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y) -
          (β : ℝ)| ≤ B * Real.exp (-c * y ^ 2) := by
  obtain ⟨c, A, hc, hA, hbase⟩ := canonical_left_base_envelope β
  let BH : ℝ := (1 + (β : ℝ)) * A ^ 2
  let BJ : ℝ := (3 / 2 : ℝ) * A ^ 2 + Real.sqrt (β : ℝ) * A
  refine ⟨c, BH + 3 * BJ, hc, ?_, ?_⟩
  · dsimp only [BH, BJ]
    have hb := β.property.1
    have hr := Real.sqrt_nonneg (β : ℝ)
    positivity
  intro y hy
  let E := Real.exp (-c * y ^ 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hEone : E ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg y))
  have hsum := hbase y hy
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
  have hh := h_left_bound β.property.1.le hf1 hA.le hE hEone hf hp
  have hj := j_left_bound β.property.1.le
    ((interfaceOrbit_characterization β).2.2 y) hA.le hE hEone hp hq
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
  change _ ≤ (BH + 3 * BJ) * E
  dsimp only [BH, BJ]
  nlinarith only [hh, hj]

theorem canonical_right_density_envelope (β : Set.Ioo (0 : ℝ) 4) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ y : ℝ, 1 ≤ y →
      |densityH (β : ℝ) ((interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).1 y)| +
      |densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)| +
      |densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
          (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)| ≤
      B * Real.exp (-c * y) := by
  obtain ⟨c, A, hc, hA, hbase⟩ := canonical_right_base_envelope β
  refine ⟨c, (6 + 2 * (β : ℝ)) * A ^ 2, hc, ?_, ?_⟩
  · have hb := β.property.1
    positivity
  intro y hy
  let E := Real.exp (-c * y)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hEone : E ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by linarith))
  have hsum := hbase y hy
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
  have hh := h_right_bound β.property.1.le hsign.1.le hsign.2.1.le
    hA.le hE hEone hf hp
  have hj := j_right_bound ((interfaceOrbit_characterization β).2.2 y)
    hA.le hE hEone hp hq
  have he : |densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
      (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)| =
      2 * |densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)| := by
    rw [canonical_energy_twice_j β y, abs_mul]
    norm_num
  rw [he]
  change _ ≤ (6 + 2 * (β : ℝ)) * A ^ 2 * E
  nlinarith only [hh, hj, mul_nonneg (sq_nonneg A) hE]

end GiantVortex.PlanarEnergyBounds

end

