module

public import GiantVortex.ExteriorBesselExteriorChart
public import GiantVortex.ExteriorBesselUnrestrictedUniqueness
public import GiantVortex.ExteriorBesselUniformPhysicalTail
import Mathlib.Tactic.NormNum

/-! Proposition 8.2. The physical constants are chosen before the bounded
amplitude set. All later cutoffs use one ball and contraction factor. -/

public section
open Set GiantVortex.RadialExterior
namespace GiantVortex.Internal

theorem exterior_bessel_v1 :
∀ (J : Set (Ioo (0 : ℝ) 4)), IsCompact J → OrdConnected J →
  ∃ Cphys : ℝ, 0 < Cphys ∧
    ∀ S : Set (ℝ × ℝ), Bornology.IsBounded S →
      ∃ Y₀ : Ioi (0 : ℝ), ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∃ ballRadius : ℝ, 0 < ballRadius ∧ ∃ κ : NNReal, κ < 1 ∧
          ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
            ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                let hn₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (hN.trans hn)
                let R₀ := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let R : Ioi (0 : ℝ) := ⟨R₀,
                  ((radialMagneticRadius_characterization (hN.trans hn) β.property.1
                    hU hmin R₀).mpr rfl).1⟩
                ∀ Y : Ioi (0 : ℝ), (Y₀ : ℝ) ≤ (Y : ℝ) →
                  let E := ExteriorC2Space β Y
                  let ball := Metric.closedBall (0 : E) ballRadius
                  ∃ T : ℝ → ℝ → E → E,
                    (∀ Ahat Bhat : ℝ, ∀ z : E,
                      ExteriorVolterraRelation n hn₀ R
                        (exteriorMagneticCoefficient n hn₀ R Ahat)
                        (exteriorScalarCoefficient β R Bhat) z (T Ahat Bhat z)) ∧
                    (∀ Ahat Bhat : ℝ,
                      ((Ahat, Bhat) ∈ S ∨ |Ahat| + |Bhat| ≤ Cphys) →
                      MapsTo (T Ahat Bhat) ball ball ∧ LipschitzOnWith κ (T Ahat Bhat) ball ∧
                        ∃ z : E, z ∈ ball ∧ T Ahat Bhat z = z ∧ ExteriorEquations R z ∧
                          ExteriorBesselCoefficients n hn₀ R
                            (exteriorMagneticCoefficient n hn₀ R Ahat)
                            (exteriorScalarCoefficient β R Bhat) z) ∧
                    (∀ A B : ℝ, ∀ z w : E,
                      ExteriorEquations R z → ExteriorBesselCoefficients n hn₀ R A B z →
                      ExteriorEquations R w → ExteriorBesselCoefficients n hn₀ R A B w → z = w) ∧
                    ∃ Ahat Bhat : ℝ, ∃ z : E,
                      0 < exteriorMagneticCoefficient n hn₀ R Ahat ∧
                      0 < exteriorScalarCoefficient β R Bhat ∧
                      |Ahat| + |Bhat| ≤ Cphys ∧ z ∈ ball ∧ T Ahat Bhat z = z ∧
                      ExteriorEquations R z ∧
                      ExteriorBesselCoefficients n hn₀ R
                        (exteriorMagneticCoefficient n hn₀ R Ahat)
                        (exteriorScalarCoefficient β R Bhat) z ∧
                      ∀ y : Ici (Y : ℝ),
                        PairedHalfLineC2.fieldG z 0 y =
                          (n : ℝ) / ((R : ℝ) + (y : ℝ)) * U.2 ((R : ℝ) + (y : ℝ)) ∧
                        PairedHalfLineC2.fieldH z 0 y = 1 - U.1 ((R : ℝ) + (y : ℝ)) :=
by
  intro J hJ hJo
  by_cases hne : J.Nonempty
  · obtain ⟨ρ, hρ, hgap⟩ := exists_exterior_bessel_spectral_gap J hJ hne
    obtain ⟨K, _, Cphys, hCphys, D, hD, N, hN, hphys⟩ :=
      exists_uniform_physical_volterra_tail J hJ hJo ρ hρ hgap
    refine ⟨Cphys, hCphys, ?_⟩
    intro S hS
    obtain ⟨M, hM, hbound⟩ := exists_common_amplitude_bound Cphys hCphys S hS
    obtain ⟨Y₁, r, hr, hchart⟩ :=
      exists_uniform_contractive_exterior_chart_containing ρ M D hρ hM.le hD
    refine ⟨⟨max (Y₁ : ℝ) K, Y₁.property.trans_le (le_max_left _ _)⟩, N, hN,
      r, hD.trans_le hr, 1 / 3, by norm_num, ?_⟩
    intro β hβ n hn U hU hmin hn₀ R₀ R Y hY E ball
    have hg := exterior_bessel_gap_pointwise J hgap β hβ
    obtain ⟨hR, hmR, hμR, a, b, ha, hb, hab, htail⟩ := hphys β hβ n hn U hU hmin
    obtain ⟨T, hT, hball⟩ :=
      hchart β R Y ((le_max_left _ _).trans hY) hg hR hmR hμR n hn₀
    refine ⟨T, hT, ?_, exterior_bessel_unrestricted_unique hρ β R Y hg hR hmR hμR n hn₀, ?_⟩
    · intro a' b' h
      obtain ⟨hmap, hlip, z, hz, hfixed, heq, hc, _⟩ := hball a' b' (hbound a' b' h)
      exact ⟨hmap, hlip, z, hz, hfixed, heq, hc⟩
    · obtain ⟨w, hw, hrel, hwval⟩ := htail Y ((le_max_right _ _).trans hY)
      obtain ⟨_, _, z, hz, hfixed, heq, hc, huniq⟩ := hball a b (hbound a b (Or.inr hab))
      have hfw : T a b w = w := exteriorVolterraRelation_unique_output n hn₀ R (hT a b w) hrel
      have hwz := huniq w (mem_closedBall_zero_iff.mpr (hw.trans hr)) hfw
      refine ⟨a, b, z, ha, hb, hab, hz, hfixed, heq, hc, ?_⟩
      rw [← hwz]
      exact hwval
  · refine ⟨1, zero_lt_one, ?_⟩
    intro S _
    refine ⟨⟨1, zero_lt_one⟩, 2, le_rfl, 1, zero_lt_one, 0, zero_lt_one, ?_⟩
    intro β hβ
    exact (hne ⟨β, hβ⟩).elim

end GiantVortex.Internal
end
