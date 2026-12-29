module

public import GiantVortex.ExteriorBesselRestriction
public import GiantVortex.ExteriorShiftedCoefficientUniqueness

/-! The shifted amplitudes of the physical fields are independent of the
starting point of the exterior representation. -/

public section
open Set
namespace GiantVortex.RadialExterior

/-- Two closed-ray representations of the same fields agree on the common
tail. Their Wronskian limits, and hence both shifted amplitudes, coincide. -/
theorem physical_shifted_amplitudes_unique {β : Ioo (0 : ℝ) 4} {n : ℕ} (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {Y Y' : Ioi (0 : ℝ)} {a b a' b' : ℝ}
    {z : ExteriorC2Space β Y} {z' : ExteriorC2Space β Y'}
    (hc : ExteriorBesselCoefficients n hn R
      (exteriorMagneticCoefficient n hn R a) (exteriorScalarCoefficient β R b) z)
    (hc' : ExteriorBesselCoefficients n hn R
      (exteriorMagneticCoefficient n hn R a') (exteriorScalarCoefficient β R b') z')
    (G H : ℝ → ℝ)
    (hz : ∀ y : Ici (Y : ℝ),
      PairedHalfLineC2.fieldG z 0 y = G y ∧ PairedHalfLineC2.fieldH z 0 y = H y)
    (hz' : ∀ y : Ici (Y' : ℝ),
      PairedHalfLineC2.fieldG z' 0 y = G y ∧ PairedHalfLineC2.fieldH z' 0 y = H y) :
    a = a' ∧ b = b' := by
  let Z : Ioi (0 : ℝ) :=
    ⟨max (Y : ℝ) (Y' : ℝ), lt_of_lt_of_le Y.property (le_max_left _ _)⟩
  have hY : (Y : ℝ) ≤ (Z : ℝ) := le_max_left _ _
  have hY' : (Y' : ℝ) ≤ (Z : ℝ) := le_max_right _ _
  obtain ⟨u, hu, _, _, hcu⟩ := exists_exterior_restriction hY z
  obtain ⟨v, hv, _, _, hcv⟩ := exists_exterior_restriction hY' z'
  have he (x : Ici (Z : ℝ)) :
      PairedHalfLineC2.fieldG u 0 x = PairedHalfLineC2.fieldG v 0 x ∧
      PairedHalfLineC2.fieldH u 0 x = PairedHalfLineC2.fieldH v 0 x := by
    have hx := hz ⟨x, hY.trans x.property⟩
    have hx' := hz' ⟨x, hY'.trans x.property⟩
    rw [(hu 0 x).1, (hv 0 x).1, (hu 0 x).2, (hv 0 x).2, hx.1, hx'.1, hx.2, hx'.2]
    exact ⟨rfl, rfl⟩
  have huv : u = v := PairedHalfLineC2.ext_value
    (fun x => (PairedHalfLineC2.expWeight_pos _ _ x).ne')
    (fun x => (PairedHalfLineC2.expWeight_pos _ _ x).ne')
    (ContinuousMap.ext (fun x => (he x).1)) (ContinuousMap.ext (fun x => (he x).2))
  subst v
  exact exteriorBesselShiftedCoefficients_unique n hn R u
    (hcu n hn R _ _ hc) (hcv n hn R _ _ hc')

end GiantVortex.RadialExterior
end
