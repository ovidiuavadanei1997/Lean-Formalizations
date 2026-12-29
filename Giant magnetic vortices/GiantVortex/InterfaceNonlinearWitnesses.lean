module

public import GiantVortex.InterfaceNonlinearEstimates

/-! Literal L² witnesses for the nonlinear remainder on the full H² carrier. -/

noncomputable section
public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.InterfaceRemainder
open IntervalH2Analysis
local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {a b : ℝ}

/-- The nonlinear L² class is determined by the value component of the H² class. -/
theorem coeFn_toLp_value (hab : a < b) (β : P) (u : IntervalH2 E a b) :
    toLp hab β u =ᵐ[volume.restrict (Icc a b)]
      fun y => interfaceNonlinearRemainder β y (u.val 0 y) := by
  filter_upwards [coeFn_toLp hab β u, represents_representative hab 0 u,
    ae_restrict_mem measurableSet_Icc] with y hq hu hy
  exact (hq hy).trans (congrArg (interfaceNonlinearRemainder β y) (hu hy).symm)

/-- One constant controls literal nonlinear L² witnesses for all fields in the full H² unit ball. -/
theorem exists_uniform_l2_remainder_witnesses (J : Set P) (hJ : IsCompact J)
    (L : ℝ) (hL : 0 < L) :
    ∃ C > 0, ∀ β : P, β ∈ J → ∀ V W : IntervalH2 E (-L) L,
      ‖V.val‖ ≤ 1 → ‖W.val‖ ≤ 1 →
      ∃ qV qW : Lp E 2 (volume.restrict (Icc (-L) L)),
        qV =ᵐ[volume.restrict (Icc (-L) L)]
          (fun y => interfaceNonlinearRemainder β y (V.val 0 y)) ∧
        qW =ᵐ[volume.restrict (Icc (-L) L)]
          (fun y => interfaceNonlinearRemainder β y (W.val 0 y)) ∧
        ‖qV - qW‖ ≤ C * (‖V.val‖ + ‖W.val‖) * ‖V.val 0 - W.val 0‖ := by
  have hab : -L < L := neg_lt_self hL
  obtain ⟨C, hC, hb⟩ := exists_uniform_lipschitz J hJ hab
  refine ⟨C, hC, ?_⟩
  intro β hβ V W hV hW
  refine ⟨toLp hab β V, toLp hab β W, coeFn_toLp_value hab β V,
    coeFn_toLp_value hab β W, ?_⟩
  change ‖toLp hab β V - toLp hab β W‖ ≤
    C * (‖V‖ + ‖W‖) * ‖V.val 0 - W.val 0‖
  simpa only [map_sub, component_apply] using hb ⟨β, hβ⟩ V W hV hW

end GiantVortex.InterfaceRemainder
end
