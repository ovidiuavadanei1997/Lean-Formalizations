module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.RadialUniformResidualH1
public import GiantVortex.RadialMinimizerBoundaryEquation
public import GiantVortex.InterfaceNonlinearWitnesses
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem boundary_residual_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        (∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let Φ := fun y => U.1 (R + y)
          let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
          let z := fun y => (WithLp.toLp 2 ![
            Φ y - (interfaceOrbit β).1 y, Γ y - (interfaceOrbit β).2 y] :
              EuclideanSpace ℝ (Fin 2))
          let rgeom := fun y => (WithLp.toLp 2 ![
            -(R + y)⁻¹ * deriv Φ y,
            -(R + y)⁻¹ * deriv Γ y + ((R + y)⁻¹) ^ 2 * Γ y] :
              EuclideanSpace ℝ (Fin 2))
          2 ≤ R ∧ 2 * L ≤ R ∧
          (∀ y ∈ Icc (-L) L,
            (WithLp.toLp 2 ![
              deriv (deriv (fun t => Φ t - (interfaceOrbit β).1 t)) y,
              deriv (deriv (fun t => Γ t - (interfaceOrbit β).2 t)) y] :
                EuclideanSpace ℝ (Fin 2)) - interfaceJacobiPotential β y (z y) =
              rgeom y + interfaceNonlinearRemainder β y (z y)) ∧
          ∃ rH1 : IntervalH1 (EuclideanSpace ℝ (Fin 2)) (-L) L,
            rH1.val 0 =ᵐ[volume.restrict (Icc (-L) L)] rgeom ∧
            rH1.val 1 =ᵐ[volume.restrict (Icc (-L) L)]
              (fun y => (WithLp.toLp 2 ![
                ((R + y)⁻¹) ^ 2 * deriv Φ y - (R + y)⁻¹ * deriv (deriv Φ) y,
                -(R + y)⁻¹ * deriv (deriv Γ) y +
                  2 * ((R + y)⁻¹) ^ 2 * deriv Γ y - 2 * ((R + y)⁻¹) ^ 3 * Γ y] :
                    EuclideanSpace ℝ (Fin 2))) ∧
            ‖rH1.val‖ ≤ C / R) ∧
        (∀ β : Ioo (0 : ℝ) 4, β ∈ J →
          ∀ V W : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-L) L,
          ‖V.val‖ ≤ 1 → ‖W.val‖ ≤ 1 →
          ∃ qV qW : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Icc (-L) L)),
            qV =ᵐ[volume.restrict (Icc (-L) L)]
              (fun y => interfaceNonlinearRemainder β y (V.val 0 y)) ∧
            qW =ᵐ[volume.restrict (Icc (-L) L)]
              (fun y => interfaceNonlinearRemainder β y (W.val 0 y)) ∧
            ‖qV - qW‖ ≤ C * (‖V.val‖ + ‖W.val‖) * ‖V.val 0 - W.val 0‖) :=
by
  intro J hJ _hJord L hL
  obtain ⟨b, hb, hbJ⟩ := hJ.exists_forall_le'
    (continuous_subtype_val.continuousOn : ContinuousOn
      (fun β : Ioo (0 : ℝ) 4 => (β : ℝ)) J) (fun β _ => β.property.1)
  obtain ⟨Cr, hCr, N, hN, hres⟩ := RadialCore.exists_uniform_actual_residual_h1 b hb L hL
  obtain ⟨Cn, hCn, hnon⟩ := InterfaceRemainder.exists_uniform_l2_remainder_witnesses J hJ L hL
  have hN2 : 2 ≤ N := by omega
  refine ⟨Cr + Cn, add_pos hCr hCn, N, hN2, ?_, ?_⟩
  intro β hβ n hn U hU hmin
  dsimp only
  let R := radialMagneticRadius (hN2.trans hn) β.property.1 hU hmin
  have hR := (radialMagneticRadius_characterization
    (hN2.trans hn) β.property.1 hU hmin R).mpr rfl
  obtain ⟨hR2, hRL, r, hr0, hr1, hr⟩ := hres n hn β (hbJ β hβ)
    β.property.2.le U hU hmin R hR.1 hR.2
  refine ⟨hR2, hRL, ?_, r, hr0, hr1, ?_⟩
  intro y hy
  have hypos : 0 < R + y := by linarith only [hy.1, hRL, hL]
  simpa only [GeometricResidualPolynomial.value, R, Matrix.cons_val_zero, Matrix.cons_val_one] using
    RadialVariation.boundary_difference_equation_of_minimum β (by omega : 1 ≤ n) hU hmin hypos
  change ‖r‖ ≤ (Cr + Cn) / R
  exact hr.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hCn.le) hR.1.le)
  intro β hβ V W hV hW
  obtain ⟨qV, qW, hqV, hqW, hq⟩ := hnon β hβ V W hV hW
  refine ⟨qV, qW, hqV, hqW, hq.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCr.le)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)

end GiantVortex.Internal
end
