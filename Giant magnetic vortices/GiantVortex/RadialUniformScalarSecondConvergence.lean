module

public import GiantVortex.RadialUniformBoundaryValues
public import GiantVortex.ScalarODEDifferenceBound
public import GiantVortex.RadialUniformLocalC2
public import GiantVortex.RadialRadiusThreshold
public import GiantVortex.InterfaceParameterWindow
import Mathlib.Tactic.Linarith

/-! The exact scalar equations upgrade uniform boundary value convergence to second-jet convergence. -/

public section
open Set
namespace GiantVortex.RadialCompactness

theorem exists_uniform_scalar_second_cutoff
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (M : ℝ) (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 5 ≤ N,
      ∀ (β : J) (n : ℕ) (hn : N ≤ n)
        (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : RadialAdmissible n β.1 U)
        (hmin : ∀ V, RadialAdmissible n β.1 V → radialEnergy n β.1 U ≤ radialEnergy n β.1 V),
        let R := radialMagneticRadius (by omega) β.1.property.1 hU hmin
        M < R ∧ ∀ η ∈ Icc 0 M,
          |U.1 (R - η) - (interfaceOrbit β.1).1 (-η)| +
            |deriv (deriv U.1) (R - η) - deriv (deriv (interfaceOrbit β.1).1) (-η)| < ε := by
  obtain ⟨b, a, hb, _ha, _hba, hbound⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨C, hC, N₀, hN₀, hlocal⟩ := RadialCore.exists_uniform_translated_c2_bounds b hb M hM
  have hK : 0 < (C + 1) ^ 2 + 3 * (C + 1) + 17 := by positivity
  obtain ⟨δ, hδ, hδsmall⟩ := exists_between (lt_min zero_lt_one (div_pos hε hK))
  obtain ⟨N₁, hN₁, hvalue⟩ := exists_uniform_boundary_value_cutoff J hJ M hM δ hδ
  obtain ⟨N₂, _hN₂, hradius⟩ := RadialCore.exists_uniform_radius_ge b hb
    (M + δ⁻¹ + 1) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), hN₀.trans (le_max_left _ _), ?_⟩
  intro β n hn U hU hmin R
  have hchar := (radialMagneticRadius_characterization (by omega : 2 ≤ n)
    β.1.property.1 hU hmin R).mpr rfl
  have hRlarge := hradius n (by omega) β.1 (hbound β.1 (subset_closure β.property))
    β.1.property.2.le U hU hmin R hchar.1 hchar.2
  refine ⟨by linarith only [hRlarge, inv_pos.mpr hδ], ?_⟩
  intro η hη
  have hy : -η ∈ Icc (-M) M := ⟨neg_le_neg hη.2, (neg_nonpos.mpr hη.1).trans hM⟩
  have hr : 0 < R - η := by linarith only [hRlarge, hη.2, inv_pos.mpr hδ]
  have hjet := (hlocal n (by omega) β.1 (hbound β.1 (subset_closure β.property))
    β.1.property.2.le U hU hmin R hchar.1 hchar.2).2.2.2.2 (-η) hy
  have hclose : |U.1 (R - η) - (interfaceOrbit β.1).1 (-η)| +
      |(n : ℝ) / (R - η) * U.2 (R - η) - (interfaceOrbit β.1).2 (-η)| < δ := by
    simpa only [R, ← sub_eq_add_neg] using hvalue β n (by omega) U hU hmin (-η) hy
  have hbounds : |(n : ℝ) / (R - η) * U.2 (R - η)| ≤ C ∧ |deriv U.1 (R - η)| ≤ C := by
    simpa only [deriv_comp_const_add, ← sub_eq_add_neg] using And.intro hjet.2.1 hjet.2.2.1
  have hH : |(interfaceOrbit β.1).2 (-η)| ≤ C + 1 := by
    linarith only [abs_sub_abs_le_abs_sub ((interfaceOrbit β.1).2 (-η))
      ((n : ℝ) / (R - η) * U.2 (R - η)), abs_sub_comm
      ((interfaceOrbit β.1).2 (-η)) ((n : ℝ) / (R - η) * U.2 (R - η)),
      hbounds.1, hclose, abs_nonneg (U.1 (R - η) - (interfaceOrbit β.1).1 (-η)),
      hδsmall.trans_le (min_le_left _ _)]
  have hf : |U.1 (R - η)| ≤ 1 := (abs_of_nonneg (hU.2.2.2.1 (R - η) hr).1).trans_le
    (RadialCap.scalar_le_one_of_minimum β.1.property.1 hU hmin (R - η) hr)
  have hg : |(interfaceOrbit β.1).1 (-η)| ≤ 1 :=
    (abs_of_pos ((interfaceOrbit_characterization β.1).2.1 (-η)).1).trans_le
      ((interfaceOrbit_characterization β.1).2.1 (-η)).2.1.le
  have hκ : |(R - η)⁻¹| ≤ δ := by
    simpa only [abs_of_pos (inv_pos.mpr hr), inv_inv] using
      (inv_le_inv₀ hr (inv_pos.mpr hδ)).mpr (by linarith only [hRlarge, hη.2])
  have heq : deriv (deriv U.1) (R - η) + (R - η)⁻¹ * deriv U.1 (R - η) =
      ((n : ℝ) / (R - η) * U.2 (R - η)) ^ 2 * U.1 (R - η) +
        (β.1 : ℝ) * U.1 (R - η) * (U.1 (R - η) ^ 2 - 1) := by
    simpa only [mul_pow, div_pow, mul_assoc] using
      ((RadialVariation.classical_equations_of_minimum (by omega : 1 ≤ n) hU hmin).2.2 (R - η) hr).1
  have hsol := ((interfaceOrbit_characterization β.1).1 _).mpr rfl
  have hsecond := scalar_acceleration_difference_le (B := C + 1) (by positivity) hδ.le hf hg
    (hbounds.1.trans (le_add_of_nonneg_right zero_le_one)) hH
    (hbounds.2.trans (le_add_of_nonneg_right zero_le_one))
    ((abs_of_pos β.1.property.1).trans_le β.1.property.2.le) hκ
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hclose.le)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hclose.le) heq (hsol.2.2.1 (-η))
  nlinarith only [hclose, hsecond,
    abs_nonneg ((n : ℝ) / (R - η) * U.2 (R - η) - (interfaceOrbit β.1).2 (-η)),
    (lt_div_iff₀ hK).mp (hδsmall.trans_le (min_le_right _ _))]

end GiantVortex.RadialCompactness
end
