module

public import GiantVortex.HalfLineSubtypeAffineIntegral
public import GiantVortex.ExteriorVolterraRelation
import Mathlib.Tactic.Ring

/-! Coordinate and measure characterization of the literal exterior Volterra integrals.
These are exact identities and integrability equivalences, not convergence estimates. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex

theorem exteriorRadialCoordinate_affine (R Y : Ioi (0 : ℝ))
    (y : Ici (Y : ℝ)) (u : Ici ((R : ℝ) + (y : ℝ))) :
    exteriorRadialCoordinate R Y
      ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩ =
      ⟨(u : ℝ), (add_pos R.property (Y.property.trans_le y.property)).trans_le u.property⟩ := by
  apply Subtype.ext
  change (R : ℝ) + ((u : ℝ) - (R : ℝ)) = (u : ℝ)
  ring

theorem exteriorMagneticIntegrand_eq_zero_of_lt (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y s : Ici (Y : ℝ)) (hsy : (s : ℝ) < (y : ℝ)) :
    exteriorMagneticIntegrand n hn R z y s = 0 := by
  have hnot : ¬exteriorRadialCoordinate R Y y ≤ exteriorRadialCoordinate R Y s := by
    change ¬((R : ℝ) + (y : ℝ) ≤ (R : ℝ) + (s : ℝ))
    simpa only [add_le_add_iff_left] using not_le_of_gt hsy
  simp only [exteriorMagneticIntegrand, exteriorMagneticGreen,
    ite_eq_right hnot, zero_mul]

theorem exteriorScalarIntegrand_eq_zero_of_lt (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y s : Ici (Y : ℝ)) (hsy : (s : ℝ) < (y : ℝ)) :
    exteriorScalarIntegrand n hn R z y s = 0 := by
  have hnot : ¬exteriorRadialCoordinate R Y y ≤ exteriorRadialCoordinate R Y s := by
    change ¬((R : ℝ) + (y : ℝ) ≤ (R : ℝ) + (s : ℝ))
    simpa only [add_le_add_iff_left] using not_le_of_gt hsy
  simp only [exteriorScalarIntegrand, exteriorScalarGreen,
    ite_eq_right hnot, zero_mul]

private theorem forward_cutoff_eq {Y : ℝ} (y : Ici Y) (f : Ici Y → ℝ)
    (hf : ∀ s : Ici Y, (s : ℝ) < (y : ℝ) → f s = 0) :
    (fun s : Ici Y => if (y : ℝ) ≤ (s : ℝ) then f s else 0) = f := by
  funext s
  by_cases h : (y : ℝ) ≤ (s : ℝ)
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    exact (hf s (lt_of_not_ge h)).symm

theorem exteriorMagneticIntegral_eq_radial (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    (∫ s : Ici (Y : ℝ), exteriorMagneticIntegrand n hn R z y s
      ∂Measure.comap (fun s : Ici (Y : ℝ) => (s : ℝ)) volume) =
      ∫ u : Ici ((R : ℝ) + (y : ℝ)), exteriorMagneticIntegrand n hn R z y
        ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩
        ∂Measure.comap (fun u : Ici ((R : ℝ) + (y : ℝ)) => (u : ℝ)) volume := by
  have h := HalfLineSubtypeIntegral.integral_forward_affine
    (R : ℝ) (Y : ℝ) y (exteriorMagneticIntegrand n hn R z y)
  rw [forward_cutoff_eq y _ (exteriorMagneticIntegrand_eq_zero_of_lt n hn R z y)] at h
  exact h

theorem exteriorScalarIntegral_eq_radial (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    (∫ s : Ici (Y : ℝ), exteriorScalarIntegrand n hn R z y s
      ∂Measure.comap (fun s : Ici (Y : ℝ) => (s : ℝ)) volume) =
      ∫ u : Ici ((R : ℝ) + (y : ℝ)), exteriorScalarIntegrand n hn R z y
        ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩
        ∂Measure.comap (fun u : Ici ((R : ℝ) + (y : ℝ)) => (u : ℝ)) volume := by
  have h := HalfLineSubtypeIntegral.integral_forward_affine
    (R : ℝ) (Y : ℝ) y (exteriorScalarIntegrand n hn R z y)
  rw [forward_cutoff_eq y _ (exteriorScalarIntegrand_eq_zero_of_lt n hn R z y)] at h
  exact h

theorem exteriorMagneticIntegrable_iff_radial (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    Integrable (exteriorMagneticIntegrand n hn R z y)
      (Measure.comap (fun s : Ici (Y : ℝ) => (s : ℝ)) volume) ↔
      Integrable (fun u : Ici ((R : ℝ) + (y : ℝ)) => exteriorMagneticIntegrand n hn R z y
        ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩)
        (Measure.comap (fun u : Ici ((R : ℝ) + (y : ℝ)) => (u : ℝ)) volume) := by
  have h := HalfLineSubtypeIntegral.integrable_forward_affine_iff
    (R : ℝ) (Y : ℝ) y (exteriorMagneticIntegrand n hn R z y)
  rw [forward_cutoff_eq y _ (exteriorMagneticIntegrand_eq_zero_of_lt n hn R z y)] at h
  exact h

theorem exteriorScalarIntegrable_iff_radial (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) :
    Integrable (exteriorScalarIntegrand n hn R z y)
      (Measure.comap (fun s : Ici (Y : ℝ) => (s : ℝ)) volume) ↔
      Integrable (fun u : Ici ((R : ℝ) + (y : ℝ)) => exteriorScalarIntegrand n hn R z y
        ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩)
        (Measure.comap (fun u : Ici ((R : ℝ) + (y : ℝ)) => (u : ℝ)) volume) := by
  have h := HalfLineSubtypeIntegral.integrable_forward_affine_iff
    (R : ℝ) (Y : ℝ) y (exteriorScalarIntegrand n hn R z y)
  rw [forward_cutoff_eq y _ (exteriorScalarIntegrand_eq_zero_of_lt n hn R z y)] at h
  exact h

theorem exteriorMagneticRaw_affine (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) (u : Ici ((R : ℝ) + (y : ℝ))) :
    let s : Ici (Y : ℝ) :=
      ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩
    exteriorMagneticRaw n hn R z s = (u : ℝ) / (n : ℝ) * PairedHalfLineC2.fieldG z 0 s := by
  dsimp only
  change (((R : ℝ) + ((u : ℝ) - (R : ℝ))) / (n : ℝ)) * _ = _
  rw [show (R : ℝ) + ((u : ℝ) - (R : ℝ)) = (u : ℝ) by ring]

theorem exteriorMagneticIntegrand_affine (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) (u : Ici ((R : ℝ) + (y : ℝ))) :
    let s : Ici (Y : ℝ) :=
      ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩
    let v : Ioi (0 : ℝ) :=
      ⟨(u : ℝ), (add_pos R.property (Y.property.trans_le y.property)).trans_le u.property⟩
    exteriorMagneticIntegrand n hn R z y s =
      ModifiedBessel.magneticGreenQuotient exteriorMagneticRate (exteriorRadialCoordinate R Y y) v *
        (-4 * exteriorMagneticRaw n hn R z s * PairedHalfLineC2.fieldH z 0 s +
          2 * exteriorMagneticRaw n hn R z s * (PairedHalfLineC2.fieldH z 0 s) ^ 2) := by
  have hle : exteriorRadialCoordinate R Y y ≤
      ⟨(u : ℝ), (add_pos R.property (Y.property.trans_le y.property)).trans_le u.property⟩ := by
    exact u.property
  dsimp only
  simp only [exteriorMagneticIntegrand, exteriorRadialCoordinate_affine,
    exteriorMagneticGreen, ite_eq_left hle]
  rfl

theorem exteriorScalarIntegrand_affine (n : ℕ) (hn : 0 < n)
    (R : Ioi (0 : ℝ)) {β : Ioo (0 : ℝ) 4} {Y : Ioi (0 : ℝ)}
    (z : ExteriorC2Space β Y) (y : Ici (Y : ℝ)) (u : Ici ((R : ℝ) + (y : ℝ))) :
    let s : Ici (Y : ℝ) :=
      ⟨(u : ℝ) - (R : ℝ), HalfLineSubtypeIntegral.translated_mem_Ici (R : ℝ) (Y : ℝ) y u⟩
    let v : Ioi (0 : ℝ) :=
      ⟨(u : ℝ), (add_pos R.property (Y.property.trans_le y.property)).trans_le u.property⟩
    let a : ℝ := exteriorMagneticRaw n hn R z s
    let H : ℝ := PairedHalfLineC2.fieldH z 0 s
    exteriorScalarIntegrand n hn R z y s =
      ModifiedBessel.scalarGreenQuotient (exteriorScalarRate β) (exteriorRadialCoordinate R Y y) v *
        ((n : ℝ) ^ 2 / (u : ℝ) ^ 2 * a ^ 2 - (n : ℝ) ^ 2 / (u : ℝ) ^ 2 * a ^ 2 * H +
          3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3) := by
  have hle : exteriorRadialCoordinate R Y y ≤
      ⟨(u : ℝ), (add_pos R.property (Y.property.trans_le y.property)).trans_le u.property⟩ := by
    exact u.property
  have hsum : (R : ℝ) + ((u : ℝ) - (R : ℝ)) = (u : ℝ) := by ring
  dsimp only
  simp only [exteriorScalarIntegrand, exteriorRadialCoordinate_affine,
    exteriorScalarGreen, ite_eq_left hle, hsum]
  rfl

end GiantVortex
end
