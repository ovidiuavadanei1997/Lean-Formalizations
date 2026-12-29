module

public import GiantVortex.ContinuousIntervalMixedInverse
public import GiantVortex.ScalarReductionOfOrder
public import GiantVortex.ScalarHalfLineGreenExtension
public import GiantVortex.ScalarHalfLineTailUniqueness
public import GiantVortex.WeberDecayingTailClassification

/-! The literal Weber mixed inverse and its unrestricted half-line characterization.
The complete Weber basis supplies tail uniqueness from value decay alone. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.WeberHalfLineScalarInverse
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

/-- A positive decaying Weber state gives the mixed inverse for every finite cutoff,
and the zero-extended response is unique among all decaying half-line solutions. -/
theorem exists_inverse_of_decaying_model {β K T : ℝ} (hβ : 0 < β) (hKT : K < T)
    (d dp : ℝ → ℝ)
    (hjets : ∀ x ∈ Ici K, HasDerivAt d (dp x) x ∧
      HasDerivAt dp ((β * x ^ 2 - β) * d x) x)
    (hpos : ∀ x ∈ Ici K, 0 < d x) (hdlim : Tendsto d atTop (𝓝 0)) :
    ∃ S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      (∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
        value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x ∧
        velocity (S F) x = responseJet d dp (companion d K) (companionJet d dp K)
          (IccExtend hKT.le F) K T x) ∧
      ∀ F : C(Icc K T, ℝ), ∃ v vp : ℝ → ℝ,
        ContinuousOn v (Ici K) ∧ ContinuousOn vp (Ici K) ∧
        (∀ x : Icc K T, v x = value (S F) x ∧ vp x = velocity (S F) x) ∧
        (∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x) ∧
        (∀ x ∈ Ico K T, HasDerivWithinAt vp
          ((β * x ^ 2 - β) * v x + IccExtend hKT.le F x) (Ico K T) x) ∧
        (∀ x ∈ Ioi T, HasDerivWithinAt vp ((β * x ^ 2 - β) * v x) (Ioi T) x) ∧
        v K = 0 ∧ Tendsto v atTop (𝓝 0) ∧
        (∀ u up : ℝ → ℝ,
          ContinuousOn u (Ici K) → ContinuousOn up (Ici K) →
          (∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x) →
          (∀ x ∈ Ico K T, HasDerivWithinAt up
            ((β * x ^ 2 - β) * u x + IccExtend hKT.le F x) (Ico K T) x) →
          (∀ x ∈ Ioi T, HasDerivWithinAt up ((β * x ^ 2 - β) * u x) (Ioi T) x) →
          u K = 0 → Tendsto u atTop (𝓝 0) →
          ∀ x ∈ Ici K, u x = v x ∧ up x = vp x) := by
  have hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x :=
    fun x hx => (hjets x hx.1).1.hasDerivWithinAt
  have hdp : ∀ x ∈ Icc K T,
      HasDerivWithinAt dp ((β * x ^ 2 - β) * d x) (Icc K T) x :=
    fun x hx => (hjets x hx.1).2.hasDerivWithinAt
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hpos x hx.1).ne'
  have hell := fun x hx => hasDerivWithinAt_companion hd hne (x := x) hx
  have hellp := fun x hx => hasDerivWithinAt_companionJet hd hdp hne (x := x) hx
  have hdc : ContinuousOn d (Icc K T) := fun x hx => (hd x hx).continuousWithinAt
  have hdpc : ContinuousOn dp (Icc K T) := fun x hx => (hdp x hx).continuousWithinAt
  obtain ⟨S, _hSop, hS⟩ := ContinuousIntervalMixedInverse.exists_mixedInverse hKT
    hdc hdpc (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne)
    hd hdp hell hellp hne (companion_left d K)
    (fun x hx => companion_wronskian d dp K (hne x hx))
  refine ⟨S, fun F x => ⟨(hS F).1 x, (hS F).2.1 x⟩, ?_⟩
  intro F
  obtain ⟨v, vp, hvc, hvpc, hres, hv, hvp, hvafter, hvK, hvlim, hvtail⟩ :=
    ScalarHalfLineGreenExtension.exists_extension hKT.le
      (fun x hx => (hjets x hx).1.hasDerivWithinAt)
      (fun x hx => (hjets x hx).2.hasDerivWithinAt) hell hellp
      (fun x hx => companion_wronskian d dp K (hne x hx))
      F.continuous.Icc_extend'.continuousOn (companion_left d K)
      (hpos T hKT.le).ne' hdlim
  refine ⟨v, vp, hvc, hvpc, fun x =>
    ⟨(hres x x.property).1.trans ((hS F).1 x).symm,
      (hres x x.property).2.trans ((hS F).2.1 x).symm⟩,
    hv, hvp, hvafter, hvK, hvlim, ?_⟩
  intro u up huc hupc hu hup huafter huK hulim
  obtain ⟨a, hat⟩ := weber_decaying_tail_proportional hβ d dp u up
    (fun x hx => ((hjets x (hKT.le.trans hx)).1.continuousAt).continuousWithinAt)
    (fun x hx => ((hjets x (hKT.le.trans hx)).2.continuousAt).continuousWithinAt)
    (huc.mono (fun _ hx => hKT.le.trans hx)) (hupc.mono (fun _ hx => hKT.le.trans hx))
    (fun x hx => hjets x (hKT.le.trans hx.le))
    (fun x hx => ⟨(hu x (hKT.le.trans hx.le)).hasDerivAt
        (Ici_mem_nhds (hKT.trans hx)),
      (huafter x hx).hasDerivAt (isOpen_Ioi.mem_nhds hx)⟩)
    (fun x hx => hpos x (hKT.le.trans hx)) hdlim hulim
  exact ScalarHalfLineTailUniqueness.eq_on_ray_of_tail_multiples hKT hdc hdpc
    (fun x hx => (hjets x hx.1.le).1) (fun x hx => (hjets x hx.1.le).2)
    hne huc hupc hvc hvpc hu hup hv hvp (huK.trans hvK.symm) hat hvtail

end GiantVortex.WeberHalfLineScalarInverse
end
