module

public import GiantVortex.RadialMagneticEndpoint
public import GiantVortex.PositiveFiniteEndpointFundamentalTheorem
import Mathlib.Tactic.Ring

/-! Finite-interval integrability of the magnetic Volterra source. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem magnetic_source_intervalIntegrable {n : ℕ} {β u : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n)
    (hU : RadialAdmissible n β U) (hu : 0 < u) :
    IntervalIntegrable (fun r => U.2 r * U.1 r ^ 2 / r) volume 0 u := by
  obtain ⟨A, hA, hi⟩ := RadialMagnetic.magnetic_source_integrable_near_zero hn hU
  have hc : ContinuousOn (fun r => 2 * U.2 r * U.1 r ^ 2 / r) (Ioi 0) :=
    ((continuousOn_const.mul hU.2.1).mul (hU.1.pow 2)).div continuousOn_id
      (fun r hr => ne_of_gt hr)
  have hrest : IntervalIntegrable (fun r => 2 * U.2 r * U.1 r ^ 2 / r) volume A (max A u) :=
    (hc.mono (fun r hr => hA.trans_le hr.1)).intervalIntegrable_of_Icc (le_max_left A u)
  have hshort : IntervalIntegrable (fun r => 2 * U.2 r * U.1 r ^ 2 / r) volume 0 u :=
    (hi.trans hrest).mono_set (by
      rw [uIcc_of_le hu.le, uIcc_of_le (hA.le.trans (le_max_left A u))]
      exact Icc_subset_Icc le_rfl (le_max_right A u))
  convert hshort.const_mul (1 / 2 : ℝ) using 1; ext r; ring

end GiantVortex.RadialCore
end
