module

public import GiantVortex.GlobalLinearIVP
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Ordinary exact linear-IVP evolution infrastructure. All maps are produced
from actual global solutions and their unrestricted uniqueness. No physical
transfer is selected here and no parameter-continuity premise is supplied. -/

public section

namespace GiantVortex.LinearIVP

local notation "E" => (Fin 4 → ℝ)

/-- Two actual solutions of the same continuous linear ODE that agree at
one real time agree on the whole real line. -/
theorem eq_of_hasDerivAt_of_eq
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (s : ℝ)
    (f g : ℝ → E)
    (hf : ∀ t : ℝ, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t : ℝ, HasDerivAt g (A t (g t)) t)
    (hfg : f s = g s) : f = g := by
  exact (existsUnique_global_linear_ivp A hA s (f s)).unique
    ⟨rfl, hf⟩ ⟨hfg.symm, hg⟩

/-- The actual solution operator for a continuous four-dimensional linear ODE
exists uniquely on the whole real line. Its complete path equation, initial
identity and uniqueness are proved, without assuming linearity of solutions. -/
theorem existsUnique_global_linear_evolution
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (s : ℝ) :
    ∃! F : ℝ → E →L[ℝ] E,
      F s = ContinuousLinearMap.id ℝ E ∧
      ∀ (z : E) (t : ℝ),
        HasDerivAt (fun u => F u z) (A t (F t z)) t := by
  classical
  let Z (z : E) : ℝ → E := (existsUnique_global_linear_ivp A hA s z).choose
  have hZ (z : E) : Z z s = z ∧ ∀ t : ℝ, HasDerivAt (Z z) (A t (Z z t)) t :=
    (existsUnique_global_linear_ivp A hA s z).choose_spec.1
  have hadd (x y : E) : Z (x + y) = fun t => Z x t + Z y t :=
    eq_of_hasDerivAt_of_eq A hA s (Z (x + y)) (fun t => Z x t + Z y t)
      (hZ (x + y)).2
      (fun t => (((hZ x).2 t).add ((hZ y).2 t)).congr_deriv
        (map_add (A t) (Z x t) (Z y t)).symm)
      ((hZ (x + y)).1.trans (congrArg₂ (fun u v : E => u + v) (hZ x).1 (hZ y).1).symm)
  have hsmul (r : ℝ) (z : E) : Z (r • z) = fun t => r • Z z t :=
    eq_of_hasDerivAt_of_eq A hA s (Z (r • z)) (fun t => r • Z z t)
      (hZ (r • z)).2
      (fun t => (((hZ z).2 t).const_smul r).congr_deriv
        (map_smul (A t) r (Z z t)).symm)
      ((hZ (r • z)).1.trans (congrArg (fun x : E => r • x) (hZ z).1).symm)
  let F (t : ℝ) : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun z => Z z t
      map_add' := fun x y => congrFun (hadd x y) t
      map_smul' := fun r z => congrFun (hsmul r z) t }
  exact ⟨F, ⟨ContinuousLinearMap.ext (fun z => (hZ z).1),
      fun z t => (hZ z).2 t⟩,
    fun G hG => funext (fun t => ContinuousLinearMap.ext (fun z =>
      congrFun (eq_of_hasDerivAt_of_eq A hA s (fun u => G u z) (Z z)
        (hG.2 z) (hZ z).2
        ((congrArg (fun M : E →L[ℝ] E => M z) hG.1).trans (hZ z).1.symm)) t))⟩

/-- At any two real times there is exactly one continuous linear equivalence
that transports every actual global solution of the continuous linear ODE. -/
theorem existsUnique_linear_transfer
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (t s : ℝ) :
    ∃! T : E ≃L[ℝ] E,
      ∀ Z : ℝ → E, (∀ u : ℝ, HasDerivAt Z (A u (Z u)) u) →
        T (Z s) = Z t := by
  obtain ⟨F, hF, _⟩ := existsUnique_global_linear_evolution A hA s
  obtain ⟨G, hG, _⟩ := existsUnique_global_linear_evolution A hA t
  have hFt (Z : ℝ → E) (hZ : ∀ u : ℝ, HasDerivAt Z (A u (Z u)) u)
      (u : ℝ) : F u (Z s) = Z u :=
    congrFun (eq_of_hasDerivAt_of_eq A hA s (fun v => F v (Z s)) Z
      (hF.2 (Z s)) hZ
      (congrArg (fun M : E →L[ℝ] E => M (Z s)) hF.1)) u
  have hGt (Z : ℝ → E) (hZ : ∀ u : ℝ, HasDerivAt Z (A u (Z u)) u)
      (u : ℝ) : G u (Z t) = Z u :=
    congrFun (eq_of_hasDerivAt_of_eq A hA t (fun v => G v (Z t)) Z
      (hG.2 (Z t)) hZ
      (congrArg (fun M : E →L[ℝ] E => M (Z t)) hG.1)) u
  let T : E ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv
    { (F t).toLinearMap with
      invFun := G s
      left_inv := fun z =>
        (hGt (fun u => F u z) (hF.2 z) s).trans
          (congrArg (fun M : E →L[ℝ] E => M z) hF.1)
      right_inv := fun z =>
        (hFt (fun u => G u z) (hG.2 z) t).trans
          (congrArg (fun M : E →L[ℝ] E => M z) hG.1) }
  exact ⟨T, fun Z hZ => hFt Z hZ t,
    fun U hU => ContinuousLinearEquiv.ext (funext (fun z =>
      (congrArg U (congrArg (fun M : E →L[ℝ] E => M z) hF.1)).symm.trans
        (hU (fun u => F u z) (hF.2 z))))⟩

end GiantVortex.LinearIVP

end
