module

public import GiantVortex.PrivateWeberVolterraBCF
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine fixed-point existence and uniqueness for the actual reflected
model Volterra equation. No physical solution or ODE characterization is defined. -/

public section

open Real Set MeasureTheory
open scoped BoundedContinuousFunction

namespace GiantVortex.PrivateWeberVolterraFixedPoint

open PrivateWeberVolterra PrivateWeberActualIntegrals PrivateWeberVolterraBCF

@[expose] noncomputable def affineVolterra {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) : Ici X →ᵇ ℝ :=
  inhomogeneousBCF hν hX hcut + volterraOperator hν hX hcut F

theorem affineVolterra_apply {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (F : Ici X →ᵇ ℝ) (x : Ici X) :
    affineVolterra hν hX hcut F x =
      -modelCoefficient ν * (x : ℝ) ^ 2 *
        ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s *
          (1 + extendRight X F s / s ^ 2) / s ^ 2 := by
  have hsum : (fun s : ℝ => inhomogeneousIntegrand ν (x : ℝ) s +
      linearIntegrand ν X F (x : ℝ) s) =
      fun s => reflectedKernel ν (x : ℝ) s * (1 + extendRight X F s / s ^ 2) / s ^ 2 := by
    funext s
    dsimp only [inhomogeneousIntegrand, linearIntegrand]
    by_cases hs : s = 0
    · simp only [hs, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        div_zero, add_zero]
    · field_simp [hs] <;> ring
  change -modelCoefficient ν * (x : ℝ) ^ 2 *
      (∫ s : ℝ in Ici X, inhomogeneousIntegrand ν (x : ℝ) s) +
    -modelCoefficient ν * (x : ℝ) ^ 2 *
      (∫ s : ℝ in Ici X, linearIntegrand ν X F (x : ℝ) s) = _
  rw [← mul_add, ← integral_add (inhomogeneousIntegrand_integrableOn hν hX hcut x)
    (linearIntegrand_integrableOn hν hX hcut F x), hsum]

theorem affineVolterra_lipschitzWith {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2) :
    LipschitzWith
      ⟨|modelCoefficient ν| / (2 * X ^ 2),
        div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))⟩
      (affineVolterra hν hX hcut) := by
  have hL := ContinuousLinearMap.lipschitzWith_of_opNorm_le
    (f := volterraOperator hν hX hcut)
    (K := ⟨|modelCoefficient ν| / (2 * X ^ 2),
      div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))⟩)
    (norm_volterraOperator_le hν hX hcut)
  apply LipschitzWith.of_dist_le_mul
  intro F G
  change dist (inhomogeneousBCF hν hX hcut + volterraOperator hν hX hcut F)
      (inhomogeneousBCF hν hX hcut + volterraOperator hν hX hcut G) ≤ _
  rw [dist_add_left]
  exact hL.dist_le_mul F G

theorem affineVolterra_contractingWith {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (hsmall : |modelCoefficient ν| / (2 * X ^ 2) < 1) :
    ContractingWith
      ⟨|modelCoefficient ν| / (2 * X ^ 2),
        div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))⟩
      (affineVolterra hν hX hcut) :=
  ⟨hsmall, affineVolterra_lipschitzWith hν hX hcut⟩

theorem exists_unique_affineVolterra_fixedPoint {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (hsmall : |modelCoefficient ν| / (2 * X ^ 2) < 1) :
    ∃! F : Ici X →ᵇ ℝ, F = affineVolterra hν hX hcut F := by
  let hc := affineVolterra_contractingWith hν hX hcut hsmall
  refine ⟨hc.fixedPoint (affineVolterra hν hX hcut), hc.fixedPoint_isFixedPt.eq.symm, ?_⟩
  intro G hG
  exact hc.fixedPoint_unique hG.symm

theorem exists_unique_volterra_equation {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (hsmall : |modelCoefficient ν| / (2 * X ^ 2) < 1) :
    ∃! F : Ici X →ᵇ ℝ, ∀ x : Ici X,
      F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
        ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s *
          (1 + extendRight X F s / s ^ 2) / s ^ 2 := by
  obtain ⟨F, hF, huniq⟩ := exists_unique_affineVolterra_fixedPoint hν hX hcut hsmall
  refine ⟨F, ?_, ?_⟩
  · intro x
    exact (congrArg (fun G : Ici X →ᵇ ℝ => G x) hF).trans
      (affineVolterra_apply hν hX hcut F x)
  · intro G hG
    apply huniq
    apply BoundedContinuousFunction.ext
    intro x
    exact (hG x).trans (affineVolterra_apply hν hX hcut G x).symm

theorem norm_le_of_affineVolterra_fixedPoint {ν X : ℝ}
    (hν : 0 < ν) (hX : 1 ≤ X) (hcut : 2 * ν ≤ X ^ 2)
    (hsmall : |modelCoefficient ν| / (2 * X ^ 2) < 1)
    (F : Ici X →ᵇ ℝ) (hF : F = affineVolterra hν hX hcut F) :
    ‖F‖ ≤ |modelCoefficient ν| / (1 - |modelCoefficient ν| / (2 * X ^ 2)) := by
  have hnorm : ‖F‖ ≤ |modelCoefficient ν| +
      (|modelCoefficient ν| / (2 * X ^ 2)) * ‖F‖ := by
    calc
      ‖F‖ = ‖inhomogeneousBCF hν hX hcut + volterraOperator hν hX hcut F‖ :=
        congrArg norm hF
      _ ≤ ‖inhomogeneousBCF hν hX hcut‖ + ‖volterraOperator hν hX hcut F‖ := norm_add_le _ _
      _ ≤ |modelCoefficient ν| + (|modelCoefficient ν| / (2 * X ^ 2)) * ‖F‖ :=
        add_le_add (norm_inhomogeneousBCF_le hν hX hcut) (norm_linearBCF_le hν hX hcut F)
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  linarith only [hnorm]

theorem exists_cutoff_small (ν : ℝ) :
    ∃ X : ℝ, 1 ≤ X ∧ 2 * ν ≤ X ^ 2 ∧
      |modelCoefficient ν| / (2 * X ^ 2) ≤ 1 / 2 := by
  let X : ℝ := 1 + 2 * |ν| + |modelCoefficient ν|
  have hX : 1 ≤ X := by dsimp only [X]; linarith only [abs_nonneg ν, abs_nonneg (modelCoefficient ν)]
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hXX : X ≤ X ^ 2 := by nlinarith only [hX]
  have hνX : 2 * ν ≤ X := by
    dsimp only [X]
    linarith only [le_abs_self ν, abs_nonneg (modelCoefficient ν)]
  have hbX : |modelCoefficient ν| ≤ X := by
    dsimp only [X]
    linarith only [abs_nonneg ν]
  refine ⟨X, hX, hνX.trans hXX, ?_⟩
  apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hXpos))).mpr
  nlinarith only [hbX.trans hXX]

theorem exists_cutoff_and_unique_volterra_equation {ν : ℝ} (hν : 0 < ν) :
    ∃ X : ℝ, 1 ≤ X ∧ 2 * ν ≤ X ^ 2 ∧
      ∃! F : Ici X →ᵇ ℝ, ∀ x : Ici X,
        F x = -modelCoefficient ν * (x : ℝ) ^ 2 *
          ∫ s : ℝ in Ici X, reflectedKernel ν (x : ℝ) s *
            (1 + extendRight X F s / s ^ 2) / s ^ 2 := by
  obtain ⟨X, hX, hcut, hsmall⟩ := exists_cutoff_small ν
  exact ⟨X, hX, hcut, exists_unique_volterra_equation hν hX hcut
    (hsmall.trans_lt (by norm_num))⟩

end GiantVortex.PrivateWeberVolterraFixedPoint

end
