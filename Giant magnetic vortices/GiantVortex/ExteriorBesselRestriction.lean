module

public import GiantVortex.PairedHalfLineC2Restriction
public import GiantVortex.ExteriorBesselVolterraCoefficients
public import GiantVortex.ExteriorEquations

/-! Actual restriction preserves the exterior equations, coefficient limits,
and all three physical jet rows, without increasing the prescribed norm. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

/-- The actual closed-ray restriction retains the equations and raw coefficients.
The candidate restriction is constructed from its genuine derivative chains. -/
theorem exists_exterior_restriction {β : Ioo (0 : ℝ) 4} {Y Z : Ioi (0 : ℝ)}
    (hYZ : (Y : ℝ) ≤ (Z : ℝ)) (z : ExteriorC2Space β Y) :
    ∃ w : ExteriorC2Space β Z,
      (∀ (j : Fin 3) (x : Ici (Z : ℝ)),
        PairedHalfLineC2.fieldG w j x = PairedHalfLineC2.fieldG z j ⟨x, hYZ.trans x.property⟩ ∧
        PairedHalfLineC2.fieldH w j x = PairedHalfLineC2.fieldH z j ⟨x, hYZ.trans x.property⟩) ∧
      ‖w‖ ≤ ‖z‖ ∧
      (∀ R : Ioi (0 : ℝ), ExteriorEquations R z → ExteriorEquations R w) ∧
      (∀ (n : ℕ) (hn : 0 < n) (R : Ioi (0 : ℝ)) (A B : ℝ),
        ExteriorBesselCoefficients n hn R A B z → ExteriorBesselCoefficients n hn R A B w) := by
  obtain ⟨w, hw, hnorm⟩ := PairedHalfLineC2.exists_exp_restriction hYZ z
  refine ⟨w, hw, hnorm, ?_, ?_⟩
  · intro R hz x
    have he := hz ⟨x, hYZ.trans x.property⟩
    dsimp only [ExteriorEquations] at he ⊢
    rw [(hw 0 x).1, (hw 1 x).1, (hw 2 x).1,
      (hw 0 x).2, (hw 1 x).2, (hw 2 x).2]
    exact he
  · intro n hn R A B hz
    let ι : Ici (Z : ℝ) → Ici (Y : ℝ) := fun x => ⟨x, hYZ.trans x.property⟩
    have hι : Tendsto ι atTop atTop := by
      apply tendsto_atTop.mpr
      intro a
      filter_upwards [eventually_ge_atTop (⟨max (Z : ℝ) (a : ℝ), le_max_left _ _⟩ : Ici (Z : ℝ))]
        with x hx
      exact (le_max_right (Z : ℝ) (a : ℝ)).trans hx
    have heG (x : Ici (Z : ℝ)) :
        exteriorMagneticWronskianCoefficient n hn R w x =
          exteriorMagneticWronskianCoefficient n hn R z (ι x) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)
      rw [ModifiedBessel.exterior_magnetic_coefficient_normalized,
        ModifiedBessel.exterior_magnetic_coefficient_normalized, (hw 0 x).1, (hw 1 x).1]
    have heH (x : Ici (Z : ℝ)) :
        exteriorScalarWronskianCoefficient R w x =
          exteriorScalarWronskianCoefficient R z (ι x) := by
      rw [ModifiedBessel.exterior_scalar_coefficient_normalized,
        ModifiedBessel.exterior_scalar_coefficient_normalized, (hw 0 x).2, (hw 1 x).2]
    exact ⟨(hz.1.comp hι).congr (fun x => (heG x).symm),
      (hz.2.comp hι).congr (fun x => (heH x).symm)⟩

end GiantVortex
end
