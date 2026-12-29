module

public import GiantVortex.InterfaceJacobiMatrix
public import GiantVortex.LeftRayLinearIVPExtension

/-! Actual unrestricted Jacobi initial-value and closed-ray extension results.
The entire physical pair is produced from the actual literal matrix field.
No profile regularity, coefficient bound, flow or compatibility is supplied. -/

public section

open Set

namespace GiantVortex.InterfaceJacobiIVP

local notation "E" => (Fin 4 → ℝ)

/-- A genuine state continuous on a closed left ray and satisfying the
literal interior matrix equation has exactly one global classical Jacobi
extension preserving all four state entries at every point of that ray.
The original f is unrestricted off the ray, including a right jump at S. -/
theorem existsUnique_jacobi_extension_of_left_ray
    (β : Set.Ioo (0 : ℝ) 4) (S : ℝ) (f : ℝ → E)
    (hf : ContinuousOn f (Iic S))
    (hdf : ∀ t : ℝ, t < S →
      HasDerivAt f (InterfaceJacobiMatrix.field β t (f t)) t) :
    ∃! U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U ∧
      ∀ t ∈ Iic S,
        (![U.1 t, U.2 t, deriv U.1 t, deriv U.2 t] : E) = f t := by
  obtain ⟨Z, hZ, huniq⟩ := LinearIVP.existsUnique_global_extension_of_left_ray
    (InterfaceJacobiMatrix.field β) (InterfaceJacobiMatrix.continuous_field β) S f hf hdf
  obtain ⟨hU, hstate⟩ := InterfaceJacobiMatrix.classical_pair_of_state β Z hZ.1
  refine ⟨((fun y => Z y 0), (fun y => Z y 1)), ⟨hU, ?_⟩, ?_⟩
  · intro t ht
    exact (hstate t).trans (hZ.2 ht)
  · intro V hV
    have heq : (fun y => ![V.1 y, V.2 y, deriv V.1 y, deriv V.2 y]) = Z :=
      huniq _ ⟨InterfaceJacobiMatrix.cauchy_hasDerivAt hV.1, hV.2⟩
    apply Prod.ext
    · funext y
      exact congrArg (fun W : ℝ → E => W y 0) heq
    · funext y
      exact congrArg (fun W : ℝ → E => W y 1) heq

end GiantVortex.InterfaceJacobiIVP

end
