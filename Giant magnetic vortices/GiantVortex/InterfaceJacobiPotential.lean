module

public import GiantVortex.Frozen.InterfaceJacobiPotentialV1
public import GiantVortex.InterfaceJacobiMatrixContinuity
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FinCases

/-! The literal Jacobi potential and its uniform coefficient continuity on finite windows. -/

noncomputable section
@[expose] public section
open Set
namespace GiantVortex.InterfacePotential
local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two rows retain the manuscript's asymmetric factors two and four. -/
theorem potential_apply (β : P) (y : ℝ) (z : E) :
    interfaceJacobiPotential β y z = WithLp.toLp 2 ![
      ((interfaceOrbit β).2 y ^ 2 + (β : ℝ) * (3 * (interfaceOrbit β).1 y ^ 2 - 1)) * z 0 +
        2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * z 1,
      4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y * z 0 +
        2 * (interfaceOrbit β).1 y ^ 2 * z 1] := by
  ext i
  fin_cases i <;> rfl

/-- Position coordinates, with zero velocity, in the four-coordinate state. -/
def positionEmbedding : E →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0,
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1, 0, 0]

/-- The acceleration coordinates of a first-order state derivative. -/
def accelerationProjection : (Fin 4 → ℝ) →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 3])

/-- The potential is exactly the position-to-acceleration block of the Jacobi system. -/
theorem eq_matrix_block (β : P) (y : ℝ) :
    interfaceJacobiPotential β y =
      accelerationProjection.comp ((InterfaceJacobiMatrix.field β y).comp positionEmbedding) := by
  ext z i
  fin_cases i <;> simp [interfaceJacobiPotential, accelerationProjection, positionEmbedding,
    InterfaceJacobiMatrix.field_apply]

/-- Spatial continuity follows from the actual canonical background. -/
theorem continuous_potential (β : P) : Continuous (interfaceJacobiPotential β) := by
  have h := (continuous_const (y := accelerationProjection)).clm_comp
    ((InterfaceJacobiMatrix.continuous_field β).clm_comp (continuous_const (y := positionEmbedding)))
  exact h.congr fun y => (eq_matrix_block β y).symm

/-- Joint continuity on any compact parameter set; connectedness is not required. -/
theorem joint_continuous (J : Set P) (hJ : IsCompact J) :
    Continuous (fun p : J × ℝ => interfaceJacobiPotential p.1.val p.2) := by
  have h := (continuous_const (y := accelerationProjection)).clm_comp
    ((InterfaceJacobiMatrix.field_joint_continuous J (by simpa only [hJ.isClosed.closure_eq] using hJ)).clm_comp
      (continuous_const (y := positionEmbedding)))
  exact h.congr fun p => (eq_matrix_block p.1.val p.2).symm

/-- The actual potential restricted to a closed finite window. -/
def window (β : P) (a b : ℝ) : C(Icc a b, E →L[ℝ] E) :=
  ⟨fun x => interfaceJacobiPotential β x, (continuous_potential β).comp continuous_subtype_val⟩

/-- Parameter continuity in the uniform operator norm on the entire window. -/
theorem continuous_window (J : Set P) (hJ : IsCompact J) (a b : ℝ) :
    Continuous (fun β : J => window β.val a b) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hp : Continuous (fun p : J × Icc a b => (p.1, (p.2 : ℝ))) :=
    continuous_fst.prodMk continuous_snd.subtype_val
  have h := (joint_continuous J hJ).comp hp
  exact h

/-- The elementary ODE estimate has coefficients uniformly bounded over a compact parameter set. -/
theorem exists_window_bound (J : Set P) (hJ : IsCompact J) (a b : ℝ) :
    ∃ M : ℝ, ∀ β : J, ‖window β.val a b‖ ≤ M := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun β : J => window β.val a b) (continuous_window J hJ a b).continuousOn
  exact ⟨M, fun β => hM β (mem_univ β)⟩

end GiantVortex.InterfacePotential
end
