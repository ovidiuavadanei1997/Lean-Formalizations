module

public import GiantVortex.InterfaceJacobiConjugation
public import GiantVortex.InterfaceJacobiCoefficients
public import GiantVortex.InterfaceJacobiCoefficientContinuity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual whole-operator time derivatives of the canonical remainders.
R acts on physical coordinates; B R T acts on spectral coordinates.
The two coordinate maps are constant in time. No parameter derivative occurs. -/

public section

open Set

namespace GiantVortex.InterfaceJacobiConjugationDeriv

open InterfaceJacobiConjugation InterfaceJacobiCoefficients InterfaceSpectralRates
open InterfaceJacobiMatrix PositiveSpectralCoordinates

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "Rates" => (Fin 2 → Ioi (0 : ℝ))

/-- The literal physical operator derivative uses the four actual canonical
coefficient derivatives, whose global regularity is proved below. -/
@[expose] noncomputable def physicalRemainderDeriv (β : P) (y : ℝ) : E →L[ℝ] E :=
  deriv (q11 β) y • entry 2 0 + deriv (q12 β) y • entry 2 1 +
    deriv (q21 β) y • entry 3 0 + deriv (q22 β) y • entry 3 1

/-- Actual derivative in spectral coordinates, with constant-in-time
coordinate maps and no supplied inverse or coefficient estimate. -/
@[expose] noncomputable def conjugatedRemainderDeriv (β : P) (y : ℝ) : E →L[ℝ] E :=
  (inverseBasis (rates β)).comp ((physicalRemainderDeriv β y).comp (basis (rates β)))

theorem physicalRemainderDeriv_apply (β : P) (y : ℝ) (z : E) :
    physicalRemainderDeriv β y z =
      ![0, 0, deriv (q11 β) y * z 0 + deriv (q12 β) y * z 1,
        deriv (q21 β) y * z 0 + deriv (q22 β) y * z 1] := by
  ext i
  fin_cases i <;> simp [physicalRemainderDeriv, entry, smul_eq_mul]

theorem conjugatedRemainderDeriv_apply (β : P) (y : ℝ) (z : E) :
    conjugatedRemainderDeriv β y z =
      ![-(deriv (q11 β) y * (z 0 + z 2) + deriv (q12 β) y * (z 1 + z 3)) / (2 * mass β 0),
        -(deriv (q21 β) y * (z 0 + z 2) + deriv (q22 β) y * (z 1 + z 3)) / (2 * mass β 1),
        (deriv (q11 β) y * (z 0 + z 2) + deriv (q12 β) y * (z 1 + z 3)) / (2 * mass β 0),
        (deriv (q21 β) y * (z 0 + z 2) + deriv (q22 β) y * (z 1 + z 3)) / (2 * mass β 1)] := by
  ext i
  fin_cases i <;> simp [conjugatedRemainderDeriv, ContinuousLinearMap.comp_apply,
    physicalRemainderDeriv_apply, basis_apply, inverseBasis_apply, rates_apply] <;>
    field_simp [ne_of_gt (mass_pos β 0), ne_of_gt (mass_pos β 1)] <;> ring

/-- Genuine derivative in the operator norm, not only after vector evaluation. -/
theorem remainder_hasDerivAt (β : P) (y : ℝ) :
    HasDerivAt (remainder β) (physicalRemainderDeriv β y) y := by
  obtain ⟨h11, h12, h21, h22⟩ := coefficients_contDiff β
  have d11 := ((h11.differentiable (by decide)) y).hasDerivAt
  have d12 := ((h12.differentiable (by decide)) y).hasDerivAt
  have d21 := ((h21.differentiable (by decide)) y).hasDerivAt
  have d22 := ((h22.differentiable (by decide)) y).hasDerivAt
  exact (((d11.smul_const (entry 2 0)).fun_add (d12.smul_const (entry 2 1))).fun_add
    (d21.smul_const (entry 3 0))).fun_add (d22.smul_const (entry 3 1))

/-- The full CLM chain rule differentiates the literal sandwich, with both
coordinate maps constant in time and their derivatives equal to zero. -/
theorem conjugatedRemainder_hasDerivAt (β : P) (y : ℝ) :
    HasDerivAt (conjugatedRemainder β) (conjugatedRemainderDeriv β y) y := by
  change HasDerivAt
    (fun t => (inverseBasis (rates β)).comp ((remainder β t).comp (basis (rates β))))
    ((inverseBasis (rates β)).comp ((physicalRemainderDeriv β y).comp (basis (rates β)))) y
  have h := (hasDerivAt_const y (inverseBasis (rates β))).clm_comp
    ((remainder_hasDerivAt β y).clm_comp (hasDerivAt_const y (basis (rates β))))
  simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    zero_add, add_zero] using h

theorem deriv_remainder (β : P) (y : ℝ) :
    deriv (remainder β) y = physicalRemainderDeriv β y :=
  (remainder_hasDerivAt β y).deriv

theorem deriv_conjugatedRemainder (β : P) (y : ℝ) :
    deriv (conjugatedRemainder β) y = conjugatedRemainderDeriv β y :=
  (conjugatedRemainder_hasDerivAt β y).deriv

/-- Global C2 operator regularity is derived from the actual canonical q
functions; it is not a new regularity premise. -/
theorem contDiff_remainders (β : P) :
    ContDiff ℝ 2 (remainder β) ∧ ContDiff ℝ 2 (conjugatedRemainder β) := by
  obtain ⟨h11, h12, h21, h22⟩ := coefficients_contDiff β
  have hR : ContDiff ℝ 2 (remainder β) :=
    (((h11.smul_const (entry 2 0)).add (h12.smul_const (entry 2 1))).add
      (h21.smul_const (entry 3 0))).add (h22.smul_const (entry 3 1))
  exact ⟨hR, contDiff_const.clm_comp (hR.clm_comp contDiff_const)⟩

/-- In particular both literal actual derivative functions are globally C1. -/
theorem contDiff_derivatives (β : P) :
    ContDiff ℝ 1 (physicalRemainderDeriv β) ∧
      ContDiff ℝ 1 (conjugatedRemainderDeriv β) := by
  obtain ⟨hR, hS⟩ := contDiff_remainders β
  have hRd : ContDiff ℝ 1 (deriv (remainder β)) := hR.deriv'
  have hSd : ContDiff ℝ 1 (deriv (conjugatedRemainder β)) := hS.deriv'
  have heR : deriv (remainder β) = physicalRemainderDeriv β := funext (deriv_remainder β)
  have heS : deriv (conjugatedRemainder β) = conjugatedRemainderDeriv β :=
    funext (deriv_conjugatedRemainder β)
  rw [heR] at hRd
  rw [heS] at hSd
  exact ⟨hRd, hSd⟩

theorem norm_physicalRemainderDeriv_le (β : P) (y : ℝ) :
    ‖physicalRemainderDeriv β y‖ ≤ |deriv (q11 β) y| + |deriv (q12 β) y| +
      |deriv (q21 β) y| + |deriv (q22 β) y| := by
  have ht (a : ℝ) (i j : Fin 4) : ‖a • entry i j‖ ≤ |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_entry_le_one i j) (abs_nonneg a)
  have h1 := norm_add_le (deriv (q11 β) y • entry 2 0) (deriv (q12 β) y • entry 2 1)
  have h2 := norm_add_le (deriv (q11 β) y • entry 2 0 + deriv (q12 β) y • entry 2 1)
    (deriv (q21 β) y • entry 3 0)
  have h3 := norm_add_le (deriv (q11 β) y • entry 2 0 + deriv (q12 β) y • entry 2 1 +
    deriv (q21 β) y • entry 3 0) (deriv (q22 β) y • entry 3 1)
  change ‖deriv (q11 β) y • entry 2 0 + deriv (q12 β) y • entry 2 1 +
    deriv (q21 β) y • entry 3 0 + deriv (q22 β) y • entry 3 1‖ ≤ _
  linarith only [h1, h2, h3, ht (deriv (q11 β) y) 2 0, ht (deriv (q12 β) y) 2 1,
    ht (deriv (q21 β) y) 3 0, ht (deriv (q22 β) y) 3 1]

theorem norm_conjugatedRemainderDeriv_le (β : P) (y : ℝ) :
    ‖conjugatedRemainderDeriv β y‖ ≤
      ‖inverseBasis (rates β)‖ * ‖physicalRemainderDeriv β y‖ * ‖basis (rates β)‖ := by
  calc
    _ ≤ ‖inverseBasis (rates β)‖ * ‖(physicalRemainderDeriv β y).comp (basis (rates β))‖ :=
      (inverseBasis (rates β)).opNorm_comp_le _
    _ ≤ ‖inverseBasis (rates β)‖ * (‖physicalRemainderDeriv β y‖ * ‖basis (rates β)‖) :=
      mul_le_mul_of_nonneg_left ((physicalRemainderDeriv β y).opNorm_comp_le _) (norm_nonneg _)
    _ = _ := by ring

/-- One actual eight-coefficient estimate gives a common order0+order1
operator bound. Constants precede every parameter and every right-tail time. -/
theorem exists_uniform_remainder_deriv_tail_bound
    (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ β ∈ J, ∀ y : ℝ, 1 ≤ y →
      ‖conjugatedRemainder β y‖ + ‖deriv (conjugatedRemainder β) y‖ ≤
        C * Real.exp (-γ * y) := by
  obtain ⟨γ, M, hγ, hM, hq⟩ := exists_uniform_right_tail_bound J hJ
  have hS : IsCompact (rates '' closure J) := hJ.image continuous_rates
  obtain ⟨K, hK, hmatrix⟩ := exists_uniform_matrix_bound (rates '' closure J) hS
  refine ⟨γ, K ^ 2 * M, hγ, by positivity, ?_⟩
  intro β hβ y hy
  have hmat := hmatrix (rates β) (mem_image_of_mem rates (subset_closure hβ))
  have hT : ‖basis (rates β)‖ ≤ K := by linarith only [hmat, norm_nonneg (inverseBasis (rates β))]
  have hB : ‖inverseBasis (rates β)‖ ≤ K := by linarith only [hmat, norm_nonneg (basis (rates β))]
  have hc (A : E →L[ℝ] E) :
      ‖(inverseBasis (rates β)).comp (A.comp (basis (rates β)))‖ ≤ K ^ 2 * ‖A‖ := by
    calc
      _ ≤ ‖inverseBasis (rates β)‖ * ‖A.comp (basis (rates β))‖ :=
        (inverseBasis (rates β)).opNorm_comp_le _
      _ ≤ ‖inverseBasis (rates β)‖ * (‖A‖ * ‖basis (rates β)‖) :=
        mul_le_mul_of_nonneg_left (A.opNorm_comp_le _) (norm_nonneg _)
      _ ≤ K * (‖A‖ * K) := mul_le_mul hB
        (mul_le_mul_of_nonneg_left hT (norm_nonneg A))
        (mul_nonneg (norm_nonneg A) (norm_nonneg _)) hK.le
      _ = _ := by ring
  have hsum : (|q11 β y| + |q12 β y| + |q21 β y| + |q22 β y|) +
      (|deriv (q11 β) y| + |deriv (q12 β) y| + |deriv (q21 β) y| + |deriv (q22 β) y|) ≤
      M * Real.exp (-γ * y) := by linarith only [hq β hβ y hy]
  rw [deriv_conjugatedRemainder]
  calc
    _ ≤ K ^ 2 * ‖remainder β y‖ + K ^ 2 * ‖physicalRemainderDeriv β y‖ :=
      add_le_add (hc (remainder β y)) (hc (physicalRemainderDeriv β y))
    _ = K ^ 2 * (‖remainder β y‖ + ‖physicalRemainderDeriv β y‖) := by ring
    _ ≤ K ^ 2 * ((|q11 β y| + |q12 β y| + |q21 β y| + |q22 β y|) +
        (|deriv (q11 β) y| + |deriv (q12 β) y| + |deriv (q21 β) y| + |deriv (q22 β) y|)) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_remainder_le β y)
        (norm_physicalRemainderDeriv_le β y)) (sq_nonneg K)
    _ ≤ K ^ 2 * (M * Real.exp (-γ * y)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg K)
    _ = (K ^ 2 * M) * Real.exp (-γ * y) := by ring

/-- Joint continuity of the actual TIME derivative, not a beta derivative. -/
theorem joint_continuous_derivative (J : Set P) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => conjugatedRemainderDeriv (z.1 : P) z.2) ∧
      Continuous (fun z : J × ℝ => deriv (conjugatedRemainder (z.1 : P)) z.2) := by
  obtain ⟨_, _, _, _, h11, h12, h21, h22⟩ :=
    InterfaceJacobiCoefficientContinuity.coefficients_joint_continuous J hJ
  have hp : Continuous (fun z : J × ℝ => physicalRemainderDeriv (z.1 : P) z.2) :=
    (((h11.smul continuous_const).add (h12.smul continuous_const)).add
      (h21.smul continuous_const)).add (h22.smul continuous_const)
  have hr : Continuous (fun z : J × ℝ => rates (z.1 : P)) :=
    continuous_rates.comp (continuous_subtype_val.comp continuous_fst)
  have hs : Continuous (fun z : J × ℝ => conjugatedRemainderDeriv (z.1 : P) z.2) :=
    (continuous_inverseBasis.comp hr).clm_comp (hp.clm_comp (continuous_basis.comp hr))
  exact ⟨hs, hs.congr (fun z => (deriv_conjugatedRemainder (z.1 : P) z.2).symm)⟩

end GiantVortex.InterfaceJacobiConjugationDeriv

end
