module

public import GiantVortex.Frozen.CoarseRadiusLocalizationV1
public import GiantVortex.InterfaceParameterWindow

/-! The magnetic-slope part of coarse radius localization on compact coupling
sets inside the interface parameter range. The degree cutoff precedes every
choice of radial minimizer. -/

public section
open Set Real
namespace GiantVortex.RadialCompactness

theorem exists_uniform_magnetic_slope_cutoff
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β : J, ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n (β.1 : ℝ) U,
      ∀ hmin : (∀ V, RadialAdmissible n (β.1 : ℝ) V →
        radialEnergy n (β.1 : ℝ) U ≤ radialEnergy n (β.1 : ℝ) V),
      let R := radialMagneticRadius (hN.trans hn) β.1.property.1 hU hmin
      |2 * (n : ℝ) / R ^ 2 - sqrt (β.1 : ℝ)| < ε := by
  obtain ⟨b, a, hb, _ha, _hba, hbound⟩ :=
    InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨N, hN, hcoarse⟩ := coarse_radius_localization
    (Icc (⟨b, hb⟩ : Ioi (0 : ℝ)) ⟨4, by norm_num⟩)
    (Subtype.isCompact_iff.mpr (by rw [image_subtype_val_Icc]; exact isCompact_Icc))
    ordConnected_Icc ε hε
  exact ⟨N, hN, fun β n hn U hU hmin =>
    (hcoarse ⟨(β.1 : ℝ), β.1.property.1⟩
      ⟨hbound β.1 (subset_closure β.property), β.1.property.2.le⟩
      n hn U hU hmin).2⟩

end GiantVortex.RadialCompactness
end
