module

public import GiantVortex.LeftlinePerturbedModelPositionsV1
public import GiantVortex.LeftlineODEVelocityContinuityV1

/-! Joint continuity of both actual perturbed ODE coordinates. The velocity
family is chosen only from already-produced genuine state witnesses; the
finite-interval ODE identity then proves its joint continuity. -/

public section

open Real Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PerturbedModelStateFamily

open WeberActualModelKernel PrivateWeberModelKernel PerturbedModelPositions

theorem exists_jointly_continuous_perturbed_state_family
    {A : Type*} [MetricSpace A] {κ Q c : ℝ}
    (ν : A → ℝ) (hνcont : Continuous ν) (hν : ∀ a, 0 < ν a)
    (hκ : 1 ≤ κ) (hcut : ∀ a, 2 * ν a ≤ κ ^ 2)
    (D0 : A → C(Iic (-κ), ℝ))
    (hD0 : Continuous (fun p : A × Iic (-κ) => D0 p.1 p.2))
    (hcomp : ∀ (a : A) (z : Iic (-κ)),
      (5 / 7 : ℝ) * weight (ν a) z ≤ D0 a z ∧
      0 < D0 a z ∧ D0 a z ≤ (9 / 7 : ℝ) * weight (ν a) z)
    (hbase : ∀ a : A, ∃ E0 : C(Iic (-κ), ℝ),
      (∀ x : Iic (-κ),
        HasDerivWithinAt (clamp (D0 a)) (E0 x) (Iic (-κ)) (x : ℝ) ∧
        HasDerivWithinAt (clamp E0)
          (((x : ℝ) ^ 2 / 4 - ν a / 2) * D0 a x) (Iic (-κ)) (x : ℝ)) ∧
      Tendsto (fun x : Iic (-κ) => D0 a x / weight (ν a) x)
        (comap (fun x : Iic (-κ) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)))
    (q : A → ℝ → ℝ) (hq : Continuous (fun p : A × ℝ => q p.1 p.2))
    (hQ : 0 ≤ Q) (hc : 0 < c)
    (hgauss : ∀ (a : A) (z : ℝ), z ≤ -2 → |q a z| ≤ Q * exp (-c * z ^ 2))
    (Xmin : ℝ) :
    ∃ X : ℝ, 2 ≤ X ∧ κ ≤ X ∧ Xmin ≤ X ∧
      ∃ Dp Ep : A → C(Iic (-X), ℝ),
        Continuous (fun p : A × Iic (-X) => Dp p.1 p.2) ∧
        Continuous (fun p : A × Iic (-X) => Ep p.1 p.2) ∧
        ∀ a : A,
          (∀ x : Iic (-X),
            HasDerivWithinAt (clamp (Dp a)) (Ep a x) (Iic (-X)) (x : ℝ) ∧
            HasDerivWithinAt (clamp (Ep a))
              (((x : ℝ) ^ 2 / 4 - ν a / 2 + q a x) * Dp a x) (Iic (-X)) (x : ℝ)) ∧
          Tendsto (fun x : Iic (-X) => Dp a x / weight (ν a) x)
            (comap (fun x : Iic (-X) => (x : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
          (∀ x : Iic (-X), 0 < Dp a x ∧
            (10 / 21 : ℝ) * weight (ν a) x ≤ Dp a x ∧
            Dp a x ≤ (12 / 7 : ℝ) * weight (ν a) x) := by
  classical
  obtain ⟨X, htwo, hκX, hmin, Dp, hDp, hper⟩ :=
    exists_common_positions_with_actual_velocity
      ν hν hκ hcut D0 hD0 hcomp hbase q hq hQ hc hgauss Xmin
  have hvel (a : A) : ∃ E : C(Iic (-X), ℝ), ∀ x : Iic (-X),
      HasDerivWithinAt (clamp (Dp a)) (E x) (Iic (-X)) (x : ℝ) ∧
      HasDerivWithinAt (clamp E)
        (((x : ℝ) ^ 2 / 4 - ν a / 2 + q a x) * Dp a x) (Iic (-X)) (x : ℝ) :=
    (hper a).1
  choose Ep hEp using hvel
  have hx : Continuous (fun p : A × Iic (-X) => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hνp : Continuous (fun p : A × Iic (-X) => ν p.1) :=
    hνcont.comp continuous_fst
  have hqp : Continuous (fun p : A × Iic (-X) => q p.1 p.2) :=
    hq.comp (continuous_fst.prodMk hx)
  have hforcing : Continuous (fun p : A × Iic (-X) =>
      (((p.2 : ℝ) ^ 2 / 4 - ν p.1 / 2 + q p.1 p.2) * Dp p.1 p.2)) :=
    ((((hx.pow 2).div_const 4).sub (hνp.div_const 2)).add hqp).mul hDp
  let f : A → C(Iic (-X), ℝ) := fun a =>
    ⟨fun x => ((x : ℝ) ^ 2 / 4 - ν a / 2 + q a x) * Dp a x,
      hforcing.comp (continuous_const.prodMk continuous_id)⟩
  have hEjoint : Continuous (fun p : A × Iic (-X) => Ep p.1 p.2) :=
    LeftlineODEVelocityContinuityV1.velocity_family_joint_continuous Dp Ep f hDp hforcing
      (fun a x => (hEp a x).1) (fun a x => (hEp a x).2)
  exact ⟨X, htwo, hκX, hmin, Dp, Ep, hDp, hEjoint, fun a => ⟨hEp a, (hper a).2⟩⟩

end GiantVortex.PerturbedModelStateFamily

end
