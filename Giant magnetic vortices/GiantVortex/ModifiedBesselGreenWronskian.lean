module

public import GiantVortex.ModifiedBesselGreenKernels
public import GiantVortex.ModifiedBesselModeDerivatives

/-! Characterization of the literal Green quotients by the actual radial
Wronskians, with the source convention `f*g' - f'*g`. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

theorem magneticGreenQuotient_eq_wronskian (q u s : Ioi (0 : ℝ)) :
    magneticGreenQuotient q u s =
      (k1 q u * i1 q s - i1 q u * k1 q s) /
        (k1 q s * deriv (fun z : ℝ => z * I 1 ((q : ℝ) * z)) (s : ℝ) -
          deriv (fun z : ℝ => z * ∫ t in Ioi (0 : ℝ),
            Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)) (s : ℝ) * i1 q s) := by
  simp only [radial_wronskian_one, magneticGreenQuotient]

theorem scalarGreenQuotient_eq_wronskian (q u s : Ioi (0 : ℝ)) :
    scalarGreenQuotient q u s =
      (k0 q u * i0 q s - i0 q u * k0 q s) /
        (k0 q s * deriv (fun z : ℝ => I 0 ((q : ℝ) * z)) (s : ℝ) -
          deriv (fun z : ℝ => ∫ t in Ioi (0 : ℝ),
            Real.exp (-((q : ℝ) * z) * Real.cosh t)) (s : ℝ) * i0 q s) := by
  simp only [radial_wronskian_zero, one_div, scalarGreenQuotient]

end GiantVortex.ModifiedBessel
end
