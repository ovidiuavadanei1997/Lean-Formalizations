module

public import GiantVortex.HalfLineGaussianJetLimits
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The reflected physical interface satisfies the literal nonlinear
half-line equations and all three endpoint limits. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.NonlinearLeft

theorem reflected_orbit_boundary {K c p : ℝ} (ha : -1 < K)
    (hc : 0 < c) (hp : 0 ≤ p) (β : Ioo (0:ℝ) 4)
    (φ g : HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
      (HalfLineGaussian.derivativeWeight ha c p))
    (hcoords : ∀ x : Ici K,
      HalfLineC1.value φ x = (interfaceOrbit β).1 (-(x:ℝ)) ∧
      HalfLineC1.velocity φ x = -deriv (interfaceOrbit β).1 (-(x:ℝ)) ∧
      HalfLineC1.value g x = (interfaceOrbit β).2 (-(x:ℝ))-Real.sqrt (β:ℝ)*(x:ℝ) ∧
      HalfLineC1.velocity g x = -deriv (interfaceOrbit β).2 (-(x:ℝ))-Real.sqrt (β:ℝ)) :
    HalfLineC1.value φ ⟨K,le_rfl⟩ = (interfaceOrbit β).1 (-K) ∧
      (∃ v q : ℝ → ℝ,
        (∀ x : Ici K, v x = HalfLineC1.velocity φ x ∧
          q x = Real.sqrt (β:ℝ)+HalfLineC1.velocity g x) ∧
        ∀ x : Ici K,
          HasDerivWithinAt v (((Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x)^2-(β:ℝ))*
            HalfLineC1.value φ x+(β:ℝ)*(HalfLineC1.value φ x)^3) (Ici K) (x:ℝ) ∧
          HasDerivWithinAt q (2*(Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x)*
            (HalfLineC1.value φ x)^2) (Ici K) (x:ℝ)) ∧
      Tendsto (HalfLineC1.value φ) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
      Tendsto (HalfLineC1.value g) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
      Tendsto (HalfLineC1.velocity g) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) := by
  have hU : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  refine ⟨(hcoords ⟨K,le_rfl⟩).1,?_,(HalfLineGaussian.jet_limits ha hc hp φ).1,
    (HalfLineGaussian.jet_limits ha hc hp g).1,(HalfLineGaussian.jet_limits ha hc hp g).2⟩
  refine ⟨fun t => -deriv (interfaceOrbit β).1 (-t),
    fun t => -deriv (interfaceOrbit β).2 (-t),?_,?_⟩
  · intro x
    exact ⟨(hcoords x).2.1.symm,(by rw [(hcoords x).2.2.2]; ring)⟩
  · intro x
    have hv : HasDerivAt (fun t => -deriv (interfaceOrbit β).1 (-t))
        (deriv (deriv (interfaceOrbit β).1) (-(x:ℝ))) (x:ℝ) := by
      simpa only [Function.comp_def,mul_neg_one,neg_neg] using
        (((hU.1.differentiable_deriv_two (-(x:ℝ))).hasDerivAt.comp (x:ℝ)
          (hasDerivAt_id (x:ℝ)).neg).fun_neg)
    have hq : HasDerivAt (fun t => -deriv (interfaceOrbit β).2 (-t))
        (deriv (deriv (interfaceOrbit β).2) (-(x:ℝ))) (x:ℝ) := by
      simpa only [Function.comp_def,mul_neg_one,neg_neg] using
        (((hU.2.1.differentiable_deriv_two (-(x:ℝ))).hasDerivAt.comp (x:ℝ)
          (hasDerivAt_id (x:ℝ)).neg).fun_neg)
    constructor
    · apply hv.hasDerivWithinAt.congr_deriv
      rw [hU.2.2.1,(hcoords x).1,(hcoords x).2.2.1]
      ring
    · apply hq.hasDerivWithinAt.congr_deriv
      rw [hU.2.2.2.1,(hcoords x).1,(hcoords x).2.2.1]
      ring

end GiantVortex.NonlinearLeft
end
