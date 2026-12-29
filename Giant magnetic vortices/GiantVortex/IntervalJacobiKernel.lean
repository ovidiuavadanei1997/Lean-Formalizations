module

public import GiantVortex.IntervalJacobiState
public import GiantVortex.Frozen.InterfaceMatchingV1

/-! The printed joining argument: actual admissible extensions force the interval kernel to vanish. -/

noncomputable section
public section
open Set Filter Topology
namespace GiantVortex.IntervalJacobi
open IntervalH2Analysis InterfacePotential
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {a b : ℝ}

/-- Admissible global extensions agree by IVP uniqueness, then nearBPS annihilates their common value. -/
theorem eq_zero_of_admissible_extensions (hab : a < b) (β : Ioo (0 : ℝ) 4)
    (u : IntervalH2 E a b) (hAu : secondOrderOperator hab (window β a b) u = 0)
    (Uleft Uright : (ℝ → ℝ) × (ℝ → ℝ))
    (hUleft : InterfaceJacobiSolution β Uleft) (hUright : InterfaceJacobiSolution β Uright)
    (hleft : ∃ A : ℝ, Tendsto (fun y : ℝ => Uleft.1 y /
      (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
        Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A))
    (hmag : Tendsto Uleft.2 atBot (𝓝 0) ∧ Tendsto (deriv Uleft.2) atBot (𝓝 0))
    (hright : Tendsto Uright.1 atTop (𝓝 0) ∧ Tendsto Uright.2 atTop (𝓝 0))
    (ha : state hab u a = ![Uleft.1 a, Uleft.2 a, deriv Uleft.1 a, deriv Uleft.2 a])
    (hb : state hab u b = ![Uright.1 b, Uright.2 b, deriv Uright.1 b, deriv Uright.2 b]) : u = 0 := by
  have hs := state_eq_global hab β u hAu Uleft hUleft ⟨a, le_rfl, hab.le⟩ ha
  have hjoin : (![Uleft.1 b, Uleft.2 b, deriv Uleft.1 b, deriv Uleft.2 b] : Fin 4 → ℝ) =
      ![Uright.1 b, Uright.2 b, deriv Uright.1 b, deriv Uright.2 b] := (hs ⟨hab.le, le_rfl⟩).symm.trans hb
  have hglobal : Uleft = Uright :=
    (InterfaceJacobiIVP.existsUnique_jacobi_pair β b
      (![Uleft.1 b, Uleft.2 b, deriv Uleft.1 b, deriv Uleft.2 b] : Fin 4 → ℝ)).unique
        ⟨hUleft, rfl⟩ ⟨hUright, hjoin.symm⟩
  have hzero : Uleft = (0, 0) :=
    (interface_matching {β} isCompact_singleton ordConnected_singleton).1
      ⟨β, mem_singleton β⟩ Uleft hUleft hleft hmag (hglobal.symm ▸ hright)
  apply representative_zero_injective hab
  rw [show representative hab 0 (0 : IntervalH2 E a b) = 0 from (representativeCLM hab 0).map_zero]
  apply ContinuousMap.ext
  intro x
  ext j
  fin_cases j
  · simpa [state, hzero] using congrFun (hs x.property) 0
  · simpa [state, hzero] using congrFun (hs x.property) 1

end GiantVortex.IntervalJacobi
end
