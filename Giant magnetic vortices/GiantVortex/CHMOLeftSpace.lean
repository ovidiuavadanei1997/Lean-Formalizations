module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.Lattice

/-!
# Bounded continuous functions on the CHMO left half-line

These literal auxiliary maps let integral estimates use real-valued functions
without assigning an arbitrary value outside the half-line. The extension is
the explicit continuous retraction to the boundary, and is exactly the given
function on its original domain. It does not select a CHMO solution.
-/

public section

open Set
open scoped BoundedContinuousFunction

namespace GiantVortex.CHMO

/-- Continuous retraction onto the left half-line by clamping at its endpoint. -/
@[expose] def leftRetraction (X : ℝ) : C(ℝ, Iic X) :=
  ⟨fun x => ⟨min x X, min_le_right x X⟩,
    (continuous_id.min continuous_const).subtype_mk (fun x => min_le_right x X)⟩

/-- Extend a bounded continuous half-line function constantly past the boundary. -/
@[expose] noncomputable def extendLeft (X : ℝ) (f : Iic X →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  f.compContinuous (leftRetraction X)

/-- The auxiliary extension preserves every value on the source half-line. -/
theorem extendLeft_apply_of_le (X : ℝ) (f : Iic X →ᵇ ℝ) (x : ℝ) (hx : x ≤ X) :
    extendLeft X f x = f ⟨x, hx⟩ := by
  change f ⟨min x X, min_le_right x X⟩ = f ⟨x, hx⟩
  congr 1
  exact Subtype.ext (min_eq_left hx)

/-- Retraction cannot increase the supremum norm. -/
theorem norm_extendLeft_le (X : ℝ) (f : Iic X →ᵇ ℝ) :
    ‖extendLeft X f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_compContinuous_le f (leftRetraction X)

/-- In fact the explicit extension is isometric, since every original point
is still evaluated on the half-line. -/
theorem norm_extendLeft (X : ℝ) (f : Iic X →ᵇ ℝ) :
    ‖extendLeft X f‖ = ‖f‖ := by
  apply le_antisymm (norm_extendLeft_le X f)
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (extendLeft X f))).2
  intro x
  have h := (extendLeft X f).norm_coe_le_norm (x : ℝ)
  simpa only [extendLeft_apply_of_le X f (x : ℝ) x.property] using h

end GiantVortex.CHMO

end
