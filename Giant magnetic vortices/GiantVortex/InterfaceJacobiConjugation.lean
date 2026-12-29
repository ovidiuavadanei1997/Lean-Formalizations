module

public import GiantVortex.InterfaceJacobiMatrix
public import GiantVortex.InterfaceJacobiCoefficients
public import GiantVortex.InterfaceJacobiCoefficientContinuity
public import GiantVortex.InterfaceSpectralRates
public import GiantVortex.PositiveSpectralCoordinates
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal source Jacobi splitting and its positive-mass conjugation.
All algebra holds on the entire four-vector carrier. Coefficient continuity
and tail estimates are produced for the actual canonical family. -/

public section

open Set

namespace GiantVortex.InterfaceJacobiConjugation

open InterfaceJacobiMatrix InterfaceJacobiCoefficients InterfaceSpectralRates
open PositiveSpectralCoordinates

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "Rates" => (Fin 2 → Ioi (0 : ℝ))

/-- The actual bottom-left remainder, with source couplings 2 and 4. -/
@[expose] noncomputable def remainder (β : P) (y : ℝ) : E →L[ℝ] E :=
  q11 β y • entry 2 0 + q12 β y • entry 2 1 +
    q21 β y • entry 3 0 + q22 β y • entry 3 1

/-- The actual asymptotic source field, in physical Cauchy-vector order. -/
@[expose] noncomputable def free (β : P) : E →L[ℝ] E :=
  entry 0 2 + entry 1 3 + (mass β 0) ^ 2 • entry 2 0 + (mass β 1) ^ 2 • entry 3 1

/-- Stable coordinates precede unstable coordinates, without ordering the two masses. -/
@[expose] noncomputable def diagonal (β : P) : E →L[ℝ] E :=
  (-mass β 0) • entry 0 0 + (-mass β 1) • entry 1 1 +
    mass β 0 • entry 2 2 + mass β 1 • entry 3 3

/-- The literal conjugated coefficient, with no supplied solution or inverse. -/
@[expose] noncomputable def conjugatedRemainder (β : P) (y : ℝ) : E →L[ℝ] E :=
  (inverseBasis (rates β)).comp ((remainder β y).comp (basis (rates β)))

theorem remainder_apply (β : P) (y : ℝ) (z : E) :
    remainder β y z = ![0, 0, q11 β y * z 0 + q12 β y * z 1,
      q21 β y * z 0 + q22 β y * z 1] := by
  ext i
  fin_cases i <;> simp [remainder, entry, smul_eq_mul]

theorem free_apply (β : P) (z : E) :
    free β z = ![z 2, z 3, (mass β 0) ^ 2 * z 0, (mass β 1) ^ 2 * z 1] := by
  ext i
  fin_cases i <;> simp [free, entry, smul_eq_mul]

theorem diagonal_apply (β : P) (z : E) :
    diagonal β z = ![-mass β 0 * z 0, -mass β 1 * z 1,
      mass β 0 * z 2, mass β 1 * z 3] := by
  ext i
  fin_cases i <;> simp [diagonal, entry, smul_eq_mul]

/-- The actual canonical field is the free field plus the literal remainder. -/
theorem field_eq_free_add_remainder (β : P) (y : ℝ) :
    InterfaceJacobiMatrix.field β y = free β + remainder β y := by
  ext z i
  fin_cases i <;> simp [InterfaceJacobiMatrix.field_apply, free_apply, remainder_apply,
    q11, q12, q21, q22, (mass_sq β).1, (mass_sq β).2] <;> ring

/-- Exact free conjugation on all vectors; only positive individual masses
appear in denominators, including when the two masses coincide. -/
theorem conjugate_free_apply (β : P) (z : E) :
    inverseBasis (rates β) (free β (basis (rates β) z)) = diagonal β z := by
  ext i
  fin_cases i <;> simp [inverseBasis_apply, free_apply, basis_apply, diagonal_apply, rates_apply] <;>
    field_simp [ne_of_gt (mass_pos β 0), ne_of_gt (mass_pos β 1)] <;> ring

/-- Every conjugated remainder vector has the actual four-coordinate image. -/
theorem conjugatedRemainder_apply (β : P) (y : ℝ) (z : E) :
    conjugatedRemainder β y z =
      ![-(q11 β y * (z 0 + z 2) + q12 β y * (z 1 + z 3)) / (2 * mass β 0),
        -(q21 β y * (z 0 + z 2) + q22 β y * (z 1 + z 3)) / (2 * mass β 1),
        (q11 β y * (z 0 + z 2) + q12 β y * (z 1 + z 3)) / (2 * mass β 0),
        (q21 β y * (z 0 + z 2) + q22 β y * (z 1 + z 3)) / (2 * mass β 1)] := by
  ext i
  fin_cases i <;> simp [conjugatedRemainder, ContinuousLinearMap.comp_apply,
    remainder_apply, basis_apply, inverseBasis_apply, rates_apply] <;>
    field_simp [ne_of_gt (mass_pos β 0), ne_of_gt (mass_pos β 1)] <;> ring

/-- The actual conjugated field equality is an equality of full operators,
independent of any state curve or mode selection. -/
theorem conjugated_field_eq (β : P) (y : ℝ) :
    (inverseBasis (rates β)).comp ((InterfaceJacobiMatrix.field β y).comp (basis (rates β))) =
      diagonal β + conjugatedRemainder β y := by
  apply ContinuousLinearMap.ext
  intro z
  change inverseBasis (rates β) (InterfaceJacobiMatrix.field β y (basis (rates β) z)) =
    diagonal β z + inverseBasis (rates β) (remainder β y (basis (rates β) z))
  rw [field_eq_free_add_remainder]
  simp only [ContinuousLinearMap.add_apply, map_add]
  rw [conjugate_free_apply]

/-- A literal matrix entry has operator norm at most one in the actual Pi norm. -/
theorem norm_entry_le_one (i j : Fin 4) : ‖entry i j‖ ≤ 1 := by
  apply (entry i j).opNorm_le_bound (by norm_num)
  intro z
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro k
  rw [entry_apply]
  by_cases hki : k = i
  · simpa only [ite_eq_left hki] using norm_le_pi_norm z j
  · simpa only [ite_eq_right hki, norm_zero] using norm_nonneg z

/-- The coefficient-entry estimate is proved on the literal operator. -/
theorem norm_remainder_le (β : P) (y : ℝ) :
    ‖remainder β y‖ ≤ |q11 β y| + |q12 β y| + |q21 β y| + |q22 β y| := by
  have hterm (a : ℝ) (i j : Fin 4) : ‖a • entry i j‖ ≤ |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_entry_le_one i j) (abs_nonneg a)
  have h1 := norm_add_le (q11 β y • entry 2 0) (q12 β y • entry 2 1)
  have h2 := norm_add_le (q11 β y • entry 2 0 + q12 β y • entry 2 1)
    (q21 β y • entry 3 0)
  have h3 := norm_add_le (q11 β y • entry 2 0 + q12 β y • entry 2 1 + q21 β y • entry 3 0)
    (q22 β y • entry 3 1)
  change ‖q11 β y • entry 2 0 + q12 β y • entry 2 1 + q21 β y • entry 3 0 +
    q22 β y • entry 3 1‖ ≤ _
  linarith only [h1, h2, h3, hterm (q11 β y) 2 0, hterm (q12 β y) 2 1,
    hterm (q21 β y) 3 0, hterm (q22 β y) 3 1]

/-- The actual operator composition has the expected three-factor bound. -/
theorem norm_conjugatedRemainder_le (β : P) (y : ℝ) :
    ‖conjugatedRemainder β y‖ ≤
      ‖inverseBasis (rates β)‖ * ‖remainder β y‖ * ‖basis (rates β)‖ := by
  calc
    ‖conjugatedRemainder β y‖ ≤ ‖inverseBasis (rates β)‖ *
        ‖(remainder β y).comp (basis (rates β))‖ :=
      (inverseBasis (rates β)).opNorm_comp_le _
    _ ≤ ‖inverseBasis (rates β)‖ * (‖remainder β y‖ * ‖basis (rates β)‖) :=
      mul_le_mul_of_nonneg_left ((remainder β y).opNorm_comp_le _) (norm_nonneg _)
    _ = _ := by ring

/-- Actual global time continuity; no whole-line coefficient bound is claimed. -/
theorem continuous_remainder (β : P) : Continuous (remainder β) := by
  obtain ⟨h11, h12, h21, h22⟩ := coefficients_contDiff β
  exact (((h11.continuous.smul continuous_const).add (h12.continuous.smul continuous_const)).add
    (h21.continuous.smul continuous_const)).add (h22.continuous.smul continuous_const)

theorem continuous_conjugatedRemainder (β : P) : Continuous (conjugatedRemainder β) :=
  continuous_const.clm_comp ((continuous_remainder β).clm_comp continuous_const)

/-- Actual joint continuity on the parameter subtype and all real times. -/
theorem joint_continuous_remainder (J : Set P) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => remainder (z.1 : P) z.2) := by
  obtain ⟨h11, h12, h21, h22, _⟩ :=
    InterfaceJacobiCoefficientContinuity.coefficients_joint_continuous J hJ
  exact (((h11.smul continuous_const).add (h12.smul continuous_const)).add
    (h21.smul continuous_const)).add (h22.smul continuous_const)

theorem joint_continuous_conjugatedRemainder (J : Set P) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => conjugatedRemainder (z.1 : P) z.2) := by
  have hr : Continuous (fun z : J × ℝ => rates (z.1 : P)) :=
    continuous_rates.comp (continuous_subtype_val.comp continuous_fst)
  exact (continuous_inverseBasis.comp hr).clm_comp
    ((joint_continuous_remainder J hJ).clm_comp (continuous_basis.comp hr))

/-- Compactness and the actual canonical scalar tail estimates produce one
positive rate and constant before all parameters and all tail times. -/
theorem exists_uniform_conjugated_tail_bound (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ gamma C : ℝ, 0 < gamma ∧ 0 < C ∧ ∀ β ∈ J, ∀ y : ℝ, 1 ≤ y →
      ‖conjugatedRemainder β y‖ ≤ C * Real.exp (-gamma * y) := by
  obtain ⟨gamma, M, hgamma, hM, hcoeff⟩ := exists_uniform_right_tail_bound J hJ
  let S : Set Rates := rates '' closure J
  have hS : IsCompact S := hJ.image continuous_rates
  obtain ⟨K, hK, hmatrix⟩ := exists_uniform_matrix_bound S hS
  refine ⟨gamma, K ^ 2 * M, hgamma, by positivity, ?_⟩
  intro β hβ y hy
  have hmat := hmatrix (rates β) (mem_image_of_mem rates (subset_closure hβ))
  have hT : ‖basis (rates β)‖ ≤ K := by linarith only [hmat, norm_nonneg (inverseBasis (rates β))]
  have hInv : ‖inverseBasis (rates β)‖ ≤ K := by linarith only [hmat, norm_nonneg (basis (rates β))]
  have hq := hcoeff β hβ y hy
  have hsum : |q11 β y| + |q12 β y| + |q21 β y| + |q22 β y| ≤ M * Real.exp (-gamma * y) := by
    linarith only [hq, abs_nonneg (deriv (q11 β) y), abs_nonneg (deriv (q12 β) y),
      abs_nonneg (deriv (q21 β) y), abs_nonneg (deriv (q22 β) y)]
  have hR : ‖remainder β y‖ ≤ M * Real.exp (-gamma * y) := (norm_remainder_le β y).trans hsum
  calc
    ‖conjugatedRemainder β y‖ ≤ ‖inverseBasis (rates β)‖ * ‖remainder β y‖ * ‖basis (rates β)‖ :=
      norm_conjugatedRemainder_le β y
    _ ≤ K * ‖remainder β y‖ * ‖basis (rates β)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInv (norm_nonneg _)) (norm_nonneg _)
    _ ≤ K * (M * Real.exp (-gamma * y)) * ‖basis (rates β)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hK.le) (norm_nonneg _)
    _ ≤ K * (M * Real.exp (-gamma * y)) * K :=
      mul_le_mul_of_nonneg_left hT (mul_nonneg hK.le (mul_nonneg hM.le (Real.exp_pos _).le))
    _ = (K ^ 2 * M) * Real.exp (-gamma * y) := by ring

end GiantVortex.InterfaceJacobiConjugation

end
