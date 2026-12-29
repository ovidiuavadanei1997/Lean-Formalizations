module

public import GiantVortex.Frozen.InterfaceRightDataV1
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

open Filter
open scoped Topology

namespace GiantVortex.InterfaceJacobiBasics

private theorem second_deriv_add {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y : ℝ) :
    deriv (deriv (f + g)) y = deriv (deriv f) y + deriv (deriv g) y := by
  have hfirst : deriv (f + g) = deriv f + deriv g :=
    funext fun t => deriv_add (hf.differentiable (by decide) t)
      (hg.differentiable (by decide) t)
  rw [hfirst]
  exact deriv_add (hf.differentiable_deriv_two y) (hg.differentiable_deriv_two y)

private theorem second_deriv_smul {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (a y : ℝ) :
    deriv (deriv (a • f)) y = a * deriv (deriv f) y := by
  have hfirst : deriv (a • f) = a • deriv f :=
    funext fun t => deriv_const_smul a (hf.differentiable (by decide) t)
  rw [hfirst, deriv_const_smul a (hf.differentiable_deriv_two y)]
  rfl

/-- The zero pair satisfies the literal homogeneous equations. -/
theorem jacobi_zero (β : Set.Ioo (0 : ℝ) 4) :
    InterfaceJacobiSolution β (0, 0) := by
  refine ⟨contDiff_const, contDiff_const, ?_, ?_⟩ <;> intro y <;> simp

/-- Adding two actual classical solutions preserves both literal equations. -/
theorem jacobi_add {β : Set.Ioo (0 : ℝ) 4}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : InterfaceJacobiSolution β U) (hV : InterfaceJacobiSolution β V) :
    InterfaceJacobiSolution β (U + V) := by
  refine ⟨hU.1.add hV.1, hU.2.1.add hV.2.1, ?_, ?_⟩
  · intro y
    change deriv (deriv (U.1 + V.1)) y = _
    rw [second_deriv_add hU.1 hV.1, hU.2.2.1 y, hV.2.2.1 y]
    change _ = ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) *
      (3 * (interfaceOrbit β).1 y ^ 2 - 1)) * (U.1 y + V.1 y) +
      2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * (U.2 y + V.2 y)
    ring
  · intro y
    change deriv (deriv (U.2 + V.2)) y = _
    rw [second_deriv_add hU.2.1 hV.2.1, hU.2.2.2 y, hV.2.2.2 y]
    change _ = 4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y *
      (U.1 y + V.1 y) + 2 * (interfaceOrbit β).1 y ^ 2 * (U.2 y + V.2 y)
    ring

/-- Scalar multiplication preserves the same actual background equations. -/
theorem jacobi_smul {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceJacobiSolution β U) (a : ℝ) :
    InterfaceJacobiSolution β (a • U) := by
  refine ⟨ContDiff.const_smul a hU.1, ContDiff.const_smul a hU.2.1, ?_, ?_⟩
  · intro y
    change deriv (deriv (a • U.1)) y = _
    rw [second_deriv_smul hU.1, hU.2.2.1 y]
    change _ = ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) *
      (3 * (interfaceOrbit β).1 y ^ 2 - 1)) * (a * U.1 y) +
      2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * (a * U.2 y)
    ring
  · intro y
    change deriv (deriv (a • U.2)) y = _
    rw [second_deriv_smul hU.2.1, hU.2.2.2 y]
    change _ = 4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y *
      (a * U.1 y) + 2 * (interfaceOrbit β).1 y ^ 2 * (a * U.2 y)
    ring

/-- The four source coordinates have their actual derivative, including both
second profile derivatives in the final two coordinates. -/
theorem hasDerivAt_cauchy {β : Set.Ioo (0 : ℝ) 4}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : InterfaceJacobiSolution β U) (y : ℝ) :
    HasDerivAt (fun t => ![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t])
      (![deriv U.1 y, deriv U.2 y,
        ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) *
          U.1 y + 2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.2 y,
        4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * U.1 y +
          2 * (interfaceOrbit β).1 y ^ 2 * U.2 y] : Fin 4 → ℝ) y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hU.1.differentiable (by decide) y).hasDerivAt
  · exact (hU.2.1.differentiable (by decide) y).hasDerivAt
  · change HasDerivAt (deriv U.1) _ y
    rw [← hU.2.2.1 y]
    exact (hU.1.differentiable_deriv_two y).hasDerivAt
  · change HasDerivAt (deriv U.2) _ y
    rw [← hU.2.2.2 y]
    exact (hU.2.1.differentiable_deriv_two y).hasDerivAt

/-- Raw right-decaying data contain zero, without a mode-existence premise. -/
theorem zero_mem_rightData (β : Set.Ioo (0 : ℝ) 4) (Y : ℝ) :
    (0 : Fin 4 → ℝ) ∈ interfaceRightData β Y := by
  refine ⟨(0, 0), jacobi_zero β, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  ext i
  fin_cases i <;> simp

/-- All raw competitors, rather than a constructed subclass, are closed under addition. -/
theorem add_mem_rightData {β : Set.Ioo (0 : ℝ) 4} {Y : ℝ} {z w : Fin 4 → ℝ}
    (hz : z ∈ interfaceRightData β Y) (hw : w ∈ interfaceRightData β Y) :
    z + w ∈ interfaceRightData β Y := by
  obtain ⟨U, hU, hξ, hψ, rfl⟩ := hz
  obtain ⟨V, hV, hν, hχ, rfl⟩ := hw
  refine ⟨U + V, jacobi_add hU hV, ?_, ?_, ?_⟩
  · change Tendsto (fun t => U.1 t + V.1 t) atTop (𝓝 0)
    simpa only [add_zero] using hξ.add hν
  · change Tendsto (fun t => U.2 t + V.2 t) atTop (𝓝 0)
    simpa only [add_zero] using hψ.add hχ
  · change ![U.1 Y, U.2 Y, deriv U.1 Y, deriv U.2 Y] +
      ![V.1 Y, V.2 Y, deriv V.1 Y, deriv V.2 Y] =
      ![U.1 Y + V.1 Y, U.2 Y + V.2 Y, deriv (U.1 + V.1) Y, deriv (U.2 + V.2) Y]
    rw [deriv_add (hU.1.differentiable (by decide) Y) (hV.1.differentiable (by decide) Y),
      deriv_add (hU.2.1.differentiable (by decide) Y) (hV.2.1.differentiable (by decide) Y)]
    ext i
    fin_cases i <;> rfl

/-- The literal decaying-data set is closed under every real scalar. -/
theorem smul_mem_rightData {β : Set.Ioo (0 : ℝ) 4} {Y : ℝ} {z : Fin 4 → ℝ}
    (hz : z ∈ interfaceRightData β Y) (a : ℝ) :
    a • z ∈ interfaceRightData β Y := by
  obtain ⟨U, hU, hξ, hψ, rfl⟩ := hz
  refine ⟨a • U, jacobi_smul hU a, ?_, ?_, ?_⟩
  · change Tendsto (fun t => a • U.1 t) atTop (𝓝 0)
    simpa only [smul_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => a) atTop (𝓝 a)).smul hξ
  · change Tendsto (fun t => a • U.2 t) atTop (𝓝 0)
    simpa only [smul_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => a) atTop (𝓝 a)).smul hψ
  · change a • ![U.1 Y, U.2 Y, deriv U.1 Y, deriv U.2 Y] =
      ![a * U.1 Y, a * U.2 Y, deriv (a • U.1) Y, deriv (a • U.2) Y]
    rw [deriv_const_smul a (hU.1.differentiable (by decide) Y),
      deriv_const_smul a (hU.2.1.differentiable (by decide) Y)]
    ext i
    fin_cases i <;> rfl

/-- The actual raw set, now bundled using the proved linear closure facts. -/
@[expose] def rightDataSubmodule (β : Set.Ioo (0 : ℝ) 4) (Y : ℝ) :
    Submodule ℝ (Fin 4 → ℝ) where
  carrier := interfaceRightData β Y
  zero_mem' := zero_mem_rightData β Y
  add_mem' := add_mem_rightData
  smul_mem' a _ hz := smul_mem_rightData hz a

/-- Bundling has exactly the original full raw set as its carrier. -/
theorem coe_rightDataSubmodule (β : Set.Ioo (0 : ℝ) 4) (Y : ℝ) :
    (rightDataSubmodule β Y : Set (Fin 4 → ℝ)) = interfaceRightData β Y := rfl

end GiantVortex.InterfaceJacobiBasics

end
