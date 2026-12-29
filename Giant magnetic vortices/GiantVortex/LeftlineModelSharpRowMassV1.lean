module

public import GiantVortex.LeftlineModelRowsV1
import Mathlib.Tactic.Ring

/-! The actual causal zero region turns the previously proved input-tail
estimate into a sharp output-position estimate on the SAME unweighted row.
The diagonal is included in the zero region. -/

public section

open Set MeasureTheory

namespace GiantVortex.LeftlineModelSharpRowMassV1

open LeftlineModelRowsV1

/-- The complete actual row has output-position mass at most B/y².
Its actual integrability and tail bound are already produced from the
literal cubic majorant; no operator or fixed point is a premise. -/
theorem shiftedModelRow_mass_le {νlo νhi Y : ℝ}
    (hνlo : 0 < νlo) (hY : 1 ≤ Y) (hcut : 2 * νhi ≤ Y ^ 2)
    (ν : Icc νlo νhi) (y : Ici Y) :
    (∫ t : ℝ in Ici 0, |shiftedModelRow ν Y y t|) ≤
      coefficientBound νhi / (y : ℝ) ^ 2 := by
  let T : ℝ := (y : ℝ) - Y
  have hT : 0 ≤ T := sub_nonneg.mpr y.property
  have hrow := shiftedModelRow_integrable_and_tail hνlo hY hcut ν y
  have htail := hrow.2 T hT
  have heq : (∫ t : ℝ in Ici 0, |shiftedModelRow ν Y y t|) =
      ∫ t : ℝ in Ici T, |shiftedModelRow ν Y y t| := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      (Ici_subset_Ici.mpr hT)
    intro t ht
    have htT : t ≤ (y : ℝ) - Y := (lt_of_not_ge ht.2).le
    rw [shiftedModelRow_zero_of_le y htT, abs_zero]
  have hYT : Y + T = (y : ℝ) := by
    dsimp only [T]
    ring
  rw [heq]
  simpa only [hYT] using htail.2

end GiantVortex.LeftlineModelSharpRowMassV1

end
