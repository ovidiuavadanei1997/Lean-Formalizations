module

public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
import GiantVortex.Algebra
import GiantVortex.BPSOrbit
import GiantVortex.PlanarEnergyBoundary
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
open Filter Set MeasureTheory
open scoped Topology
namespace GiantVortex.BPS
open PlanarEnergyLocal PlanarEnergyBoundary

private theorem density_identity (f g p q : ℝ) (hp : p = g * f) (hq : q = f ^ 2 - 1) :
    densityE 1 f g p q = q ^ 2 + 2 * g ^ 2 * f ^ 2 := by
  unfold densityE
  rw [Algebra.bps_surface_square, hp, hq]
  ring

theorem surface_energy_zero (β : Ioo (0 : ℝ) 4) (hβ : (β : ℝ) = 1) :
    surfaceEnergy β = 0 := by
  let f := (interfaceOrbit β).1
  let g := (interfaceOrbit β).2
  let e := fun y => densityE (β : ℝ) (f y) (g y) (deriv f y) (deriv g y)
  have he (y : ℝ) : e y = (deriv g y) ^ 2 + 2 * g y ^ 2 * f y ^ 2 := by
    obtain ⟨hp, hq⟩ := first_order β hβ y
    unfold e
    rw [hβ]
    exact density_identity _ _ _ _ hp hq
  have hd (y : ℝ) : HasDerivAt (fun t => g t * deriv g t) (e y) y := by
    rw [he]
    exact canonical_magnetic_product_hasDerivAt β y
  have hcut (L : ℝ) : (∫ y in Ioi (-L), e y) = 0 - g (-L) * deriv g (-L) :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ => hd y)
      (fun y _ => by rw [he]; positivity) (canonical_right_product_zero β)
  apply Eq.symm
  apply ((surfaceEnergy_characterization β).1 0).mp
  change Tendsto (fun L => (∫ y in Ioi (-L), e y) - (β : ℝ) * L) atTop (𝓝 0)
  have hl := (canonical_left_product_remainder β).comp tendsto_neg_atTop_atBot
  have ht := hl.neg
  rw [neg_zero] at ht
  apply ht.congr (fun L => ?_)
  rw [hcut]
  simp only [Function.comp_def, g]
  ring

end GiantVortex.BPS
end
