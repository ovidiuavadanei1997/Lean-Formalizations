module

public import GiantVortex.NonlinearLeftWeightBounds
public import Mathlib.Topology.ContinuousMap.Algebra

/-! Literal continuous polynomial sources; no solution is chosen here. -/

noncomputable section
public section
namespace GiantVortex.NonlinearLeft
variable {α : Type*} [TopologicalSpace α]

@[expose] def scalarSourceMap (β : ℝ) (G φ h : C(α, ℝ)) : C(α, ℝ) :=
  ((2 : ℝ) • G * h + h ^ 2 + β • φ ^ 2) * φ

@[expose] def magneticSourceMap (G φ h : C(α, ℝ)) : C(α, ℝ) :=
  (2 : ℝ) • ((G + h) * φ ^ 2)

theorem scalarSourceMap_apply (β : ℝ) (G φ h : C(α, ℝ)) (x : α) :
    scalarSourceMap β G φ h x = scalarSource β (G x) (φ x) (h x) := rfl

theorem magneticSourceMap_apply (G φ h : C(α, ℝ)) (x : α) :
    magneticSourceMap G φ h x = magneticSource (G x) (φ x) (h x) := (mul_assoc _ _ _).symm

theorem scalarSourceMap_zero (β : ℝ) (G : C(α, ℝ)) : scalarSourceMap β G 0 0 = 0 := by
  simp only [scalarSourceMap, mul_zero]

theorem magneticSourceMap_zero (G : C(α, ℝ)) : magneticSourceMap G 0 0 = 0 := by
  simp only [magneticSourceMap, zero_pow (by decide : 2 ≠ 0), mul_zero, smul_zero]

end GiantVortex.NonlinearLeft
end
