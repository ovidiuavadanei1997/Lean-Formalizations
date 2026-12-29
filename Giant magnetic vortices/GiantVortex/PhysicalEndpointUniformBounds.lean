module

public import GiantVortex.ActualScalarGaussianBoundsRegular
public import GiantVortex.PhysicalScalarEndpointBound
public import GiantVortex.PhysicalMagneticTailBounds
public import GiantVortex.MagneticEndpointWeight
import GiantVortex.RadialUniformMagneticSlope
import Mathlib.Tactic.Linarith

/-! Common endpoint bounds, before selecting the logarithmic cutoff or its tail size. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_physical_endpoint_bounds
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        ∀ T δ : ℝ, ∀ hKT : K < T, ∀ hTR : T < R,
          2 * T < R - 1 → 0 ≤ δ → δ ≤ 1 →
          let Φ : ℝ → ℝ := fun η => U.1 (R - η)
          let Γ₀ : ℝ → ℝ := fun η => (n : ℝ) / (R - η) - n * (R - η) / R ^ 2
          let Ψ : ℝ → ℝ := fun η => Real.sqrt (R - η) * Φ η
          let H : ℝ → ℝ := fun η => (n : ℝ) / (R - η) * U.2 (R - η) - Γ₀ η
          ∀ D E : C(Ico K R, ℝ),
            D ⟨K, le_rfl, hKT.trans hTR⟩ = 1 →
            (∃ F G : ℝ → ℝ,
              (∀ x : Ico K R, F x = D x ∧ G x = E x) ∧
              (∀ x : Ico K R,
                HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
                HasDerivWithinAt G
                  (((Γ₀ x) ^ 2 - (β : ℝ) - 1 / (4 * (R - x) ^ 2)) * D x)
                  (Ico K R) (x : ℝ))) →
            (∃ a : ℝ, 0 < a ∧ Tendsto
              (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
              (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a)) →
            (∀ η ∈ Ico T R, |Φ η| + (1 + η)⁻¹ * |deriv Φ η| ≤ δ) →
            |H T| + (1 + T)⁻¹ * |deriv H T| ≤ C * R ^ (9 : ℕ) * δ ^ 2 ∧
            |Ψ T * E ⟨T, hKT.le, hTR⟩ - deriv Ψ T * D ⟨T, hKT.le, hTR⟩| /
              (|D ⟨T, hKT.le, hTR⟩| + (1 + T)⁻¹ * |E ⟨T, hKT.le, hTR⟩|) ≤
                C * R ^ (9 : ℕ) * δ ^ 2 := by
  obtain ⟨α, hα, l, _hl, B, _hB, K₀, hK₀, hregular⟩ :=
    ActualScalarGaussianBounds.exists_regular_estimates J hJ
  refine ⟨max 8 (16 / α), lt_of_lt_of_le (by norm_num) (le_max_left _ _), K₀, hK₀,
    fun K hK => ?_⟩
  obtain ⟨Ng, hNg, hg⟩ := hregular K hK
  obtain ⟨Ns, _hNs, hs⟩ := RadialCompactness.exists_uniform_magnetic_slope_cutoff J hJ 1 zero_lt_one
  refine ⟨max Ng (max Ns 6), hNg.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R T δ hKT hTR hgeometry hδ hδ1 Φ Γ₀ Ψ H D E hDK hODE hlim htail
  have hn6 : 6 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hT : 1 ≤ T := by linarith only [hK₀, hK, hKT]
  have hR : 2 ≤ R := by linarith only [hgeometry, hT]
  have ht : 1 ≤ R - T := by linarith only [hgeometry, hT]
  have hν : Real.sqrt (β : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by nlinarith only [β.property.2]⟩
  have hslope : 2 * ((n : ℝ) / R ^ 2) - Real.sqrt (β : ℝ) < 1 := by
    simpa only [mul_div_assoc] using (abs_lt.mp
      (hs ⟨β, hβ⟩ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) U hU hmin)).2
  have hscale : (n : ℝ) ≤ 2 * R ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos (by linarith only [hR]))).mp (by linarith only [hslope, hν])
  have hE := ((radialMagneticRadius_characterization (by omega : 2 ≤ n)
    β.property.1 hU hmin R).2 rfl).2
  have hsmall : ∀ r ∈ Ioc 0 (R - T), |U.1 r| ≤ δ := by
    intro r hr
    have hh := htail (R - r) ⟨by linarith only [hr.2], sub_lt_self R hr.1⟩
    simpa only [Φ, sub_sub_cancel] using (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr (by linarith only [hr.2, hT]))
        (abs_nonneg (deriv Φ (R - r))))).trans hh
  obtain ⟨F, G, hvalues, hjets⟩ := hODE
  obtain ⟨hpositive, hratio, hnormalized⟩ := hg β hβ n ((le_max_left _ _).trans hn) U hU hmin
    (hKT.trans hTR) D E F G hDK hvalues hjets hlim
  have hscalar := physical_scalar_endpoint_bound hn6 β.property.1 β.property.2.le hU hmin hR
    hscale hE hKT hTR hT ht hδ hδ1 hα hsmall D E
    (fun x => by simpa only [(hvalues x).1] using (hpositive x).1)
    (fun x y hxy => by simpa only [(hvalues x).1, (hvalues y).1] using hratio x y hxy)
    hnormalized.1 hnormalized.2
  have hm := magnetic_discrepancy_bounds_of_scalar_tail hn6 β.property.1 β.property.2.le hU hmin
    hR hE ht hδ hsmall (show R - T ∈ Ioc 0 (R - T) from ⟨sub_pos.mpr hTR, le_rfl⟩)
  have hmag := magnetic_endpoint_weighted_bound hscale (by linarith only [hR])
    (sub_pos.mpr hTR).le (sub_le_self R (zero_le_one.trans hT))
    (inv_le_one_of_one_le₀ (by linarith only [hT] : 1 ≤ 1 + T)) hm.1 hm.2
  exact ⟨hmag.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith only [hR]) 9))
      (sq_nonneg δ)),
    hscalar.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith only [hR]) 9))
      (sq_nonneg δ))⟩

end GiantVortex.RadialCore
end
