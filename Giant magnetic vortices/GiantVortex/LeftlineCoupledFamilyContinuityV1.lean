module

public import GiantVortex.LeftlineODEVelocityContinuityV1
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Parameter continuity of the SAME actual coupled state. Literal operator
position identities produce joint positions; true within-ODE compatibility
then produces joint velocities. No velocity continuity is a premise. -/

public section

open Real Set
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineCoupledFamilyContinuityV1

open WeberActualModelKernel

private theorem continuous_applied_family {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : A → E →L[ℝ] E) (u : A → E) (hS : Continuous S) (hu : Continuous u) :
    Continuous (fun a => S a (u a)) := hS.clm_apply hu

/-- The actual normalized operator formulas produce jointly continuous
positions from the norm-continuous BCF/operator families. -/
theorem positions_joint_continuous {A : Type*} [TopologicalSpace A] {Y : ℝ}
    (δ : ℝ) (D p ξ ψ : A → C(Iic (-Y), ℝ))
    (hD : Continuous (fun z : A × Iic (-Y) => D z.1 z.2))
    (hp : Continuous (fun z : A × Iic (-Y) => p z.1 z.2))
    (S : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ)) (hS : Continuous S)
    (u : A → Ici Y →ᵇ ℝ) (hu : Continuous u)
    (hξ : ∀ a y, ξ a y = D a y * (1 + exp (-δ * (y : ℝ) ^ 2) *
      S a (u a) (projIci Y (-(y : ℝ)))))
    (hψ : ∀ a y, ψ a y = p a y * u a (projIci Y (-(y : ℝ)))) :
    Continuous (fun z : A × Iic (-Y) => ξ z.1 z.2) ∧
      Continuous (fun z : A × Iic (-Y) => ψ z.1 z.2) := by
  have hy : Continuous (fun z : A × Iic (-Y) => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hreflect : Continuous (fun z : A × Iic (-Y) => projIci Y (-(z.2 : ℝ))) :=
    ((continuous_const.max hy.neg)).subtype_mk (fun z => le_max_left Y (-(z.2 : ℝ)))
  have hSu : Continuous (fun a => S a (u a)) := continuous_applied_family S u hS hu
  have hEvalS : Continuous (fun z : A × Iic (-Y) =>
      S z.1 (u z.1) (projIci Y (-(z.2 : ℝ)))) :=
    continuous_eval.comp ((hSu.comp continuous_fst).prodMk hreflect)
  have hEvalu : Continuous (fun z : A × Iic (-Y) =>
      u z.1 (projIci Y (-(z.2 : ℝ)))) :=
    continuous_eval.comp ((hu.comp continuous_fst).prodMk hreflect)
  have heta : Continuous (fun z : A × Iic (-Y) => exp (-δ * (z.2 : ℝ) ^ 2)) :=
    (continuous_const.mul (hy.pow 2)).rexp
  refine ⟨?_, ?_⟩
  · exact (hD.mul (continuous_const.add (heta.mul hEvalS))).congr
      (fun z => (hξ z.1 z.2).symm)
  · exact (hp.mul hEvalu).congr (fun z => (hψ z.1 z.2).symm)

/-- Joint positions and the actual coupled within jets produce both jointly
continuous actual velocities on the full closed ray, including its endpoint. -/
theorem velocities_joint_continuous {A : Type*} [TopologicalSpace A] {b : ℝ}
    (ξ ξp ψ ψp V c d r : A → C(Iic b, ℝ))
    (hξ : Continuous (fun z : A × Iic b => ξ z.1 z.2))
    (hψ : Continuous (fun z : A × Iic b => ψ z.1 z.2))
    (hV : Continuous (fun z : A × Iic b => V z.1 z.2))
    (hc : Continuous (fun z : A × Iic b => c z.1 z.2))
    (hd : Continuous (fun z : A × Iic b => d z.1 z.2))
    (hr : Continuous (fun z : A × Iic b => r z.1 z.2))
    (hjets : ∀ a (y : Iic b),
      HasDerivWithinAt (clamp (ξ a)) (ξp a y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp (ψ a)) (ψp a y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp (ξp a)) (V a y * ξ a y + c a y * ψ a y) (Iic b) y.val ∧
      HasDerivWithinAt (clamp (ψp a)) (d a y * ξ a y + r a y * ψ a y) (Iic b) y.val) :
    Continuous (fun z : A × Iic b => ξp z.1 z.2) ∧
      Continuous (fun z : A × Iic b => ψp z.1 z.2) := by
  let f : A → C(Iic b, ℝ) := fun a =>
    ⟨fun y => V a y * ξ a y + c a y * ψ a y,
      ((V a).continuous.mul (ξ a).continuous).add ((c a).continuous.mul (ψ a).continuous)⟩
  let g : A → C(Iic b, ℝ) := fun a =>
    ⟨fun y => d a y * ξ a y + r a y * ψ a y,
      ((d a).continuous.mul (ξ a).continuous).add ((r a).continuous.mul (ψ a).continuous)⟩
  have hf : Continuous (fun z : A × Iic b => f z.1 z.2) := (hV.mul hξ).add (hc.mul hψ)
  have hg : Continuous (fun z : A × Iic b => g z.1 z.2) := (hd.mul hξ).add (hr.mul hψ)
  exact ⟨LeftlineODEVelocityContinuityV1.velocity_family_joint_continuous ξ ξp f hξ hf
    (fun a y => (hjets a y).1) (fun a y => (hjets a y).2.2.1),
    LeftlineODEVelocityContinuityV1.velocity_family_joint_continuous ψ ψp g hψ hg
      (fun a y => (hjets a y).2.1) (fun a y => (hjets a y).2.2.2)⟩

/-- The actual positive scalar coordinate normalizes the SAME four-state
family continuously; its first coordinate is literally one. -/
theorem normalized_cauchy_state_joint_continuous
    {A : Type*} [TopologicalSpace A] {b : ℝ}
    (ξ ξp ψ ψp : A → C(Iic b, ℝ))
    (hξ : Continuous (fun z : A × Iic b => ξ z.1 z.2))
    (hξp : Continuous (fun z : A × Iic b => ξp z.1 z.2))
    (hψ : Continuous (fun z : A × Iic b => ψ z.1 z.2))
    (hψp : Continuous (fun z : A × Iic b => ψp z.1 z.2))
    (hpos : ∀ a y, 0 < ξ a y) :
    Continuous (fun z : A × Iic b =>
      (![1, ψ z.1 z.2 / ξ z.1 z.2, ξp z.1 z.2 / ξ z.1 z.2,
        ψp z.1 z.2 / ξ z.1 z.2] : Fin 4 → ℝ)) := by
  apply continuous_pi
  intro i
  have hne : ∀ z : A × Iic b, ξ z.1 z.2 ≠ 0 := fun z => (hpos z.1 z.2).ne'
  fin_cases i
  · exact continuous_const
  · exact hψ.div hξ hne
  · exact hξp.div hξ hne
  · exact hψp.div hξ hne

end GiantVortex.LeftlineCoupledFamilyContinuityV1

end
