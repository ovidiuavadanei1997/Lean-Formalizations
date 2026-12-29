module

public import GiantVortex.LeftlineActualKernelParameterContinuityV1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite-interval identity recovers the actual velocity from the jointly
continuous position and second-derivative families. Endpoint derivatives
remain within the same closed ray; ordinary derivatives are used only at
strict interior points in the finite FTC proof. -/

public section

open Set MeasureTheory

namespace GiantVortex.LeftlineODEVelocityContinuityV1

open WeberActualModelKernel ActualKernelParameterContinuity

/-- The backward unit interval stays inside the full source closed ray. -/
theorem velocity_eq_backward_difference_plus_integral {c : ℝ}
    (u v f : C(Iic c, ℝ))
    (hu : ∀ x : Iic c, HasDerivWithinAt (clamp u) (v x) (Iic c) (x : ℝ))
    (hv : ∀ x : Iic c, HasDerivWithinAt (clamp v) (f x) (Iic c) (x : ℝ))
    (y : Iic c) :
    v y = u y - u ⟨(y : ℝ) - 1, by change (y : ℝ) - 1 ≤ c; linarith only [(show (y : ℝ) ≤ c from y.property)]⟩ +
      ∫ t : ℝ in ((y : ℝ) - 1)..(y : ℝ),
        (t - ((y : ℝ) - 1)) * clamp f t := by
  have ha : (y : ℝ) - 1 ≤ c := by linarith only [(show (y : ℝ) ≤ c from y.property)]
  let G : ℝ → ℝ := fun t => (t - ((y : ℝ) - 1)) * clamp v t - clamp u t
  let F : ℝ → ℝ := fun t => (t - ((y : ℝ) - 1)) * clamp f t
  have hGc : Continuous G :=
    ((continuous_id.sub continuous_const).mul (clamp_continuous v)).sub (clamp_continuous u)
  have hFc : Continuous F :=
    (continuous_id.sub continuous_const).mul (clamp_continuous f)
  have hd (t : ℝ) (ht : t ∈ Ioo ((y : ℝ) - 1) (y : ℝ)) : HasDerivAt G (F t) t := by
    have htc : t < c := ht.2.trans_le y.property
    have hdu := (hu ⟨t, htc.le⟩).hasDerivAt (Iic_mem_nhds htc)
    have hdv := (hv ⟨t, htc.le⟩).hasDerivAt (Iic_mem_nhds htc)
    have hh := (((hasDerivAt_id t).sub_const ((y : ℝ) - 1)).mul hdv).sub hdu
    apply hh.congr_deriv
    dsimp only [F]
    rw [clamp_apply v htc.le, clamp_apply f htc.le]
    simp only [id_eq]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (y : ℝ) - 1 ≤ (y : ℝ) by linarith)
    hGc.continuousOn hd (hFc.intervalIntegrable (μ := volume) _ _)
  dsimp only [G, F] at hi
  rw [clamp_apply v y.property, clamp_apply u y.property,
    clamp_apply v ha, clamp_apply u ha,
    show (y : ℝ) - ((y : ℝ) - 1) = 1 by ring,
    sub_self, one_mul, zero_mul, zero_sub] at hi
  linarith only [hi]

/-- Jointly continuous integrands have jointly continuous actual finite
integrals with both endpoints varying. Integrability is produced first. -/
theorem interval_integral_joint_continuous {A : Type*} [TopologicalSpace A]
    (f : A → ℝ → ℝ) (hf : Continuous (fun p : A × ℝ => f p.1 p.2)) :
    Continuous (fun p : A × (ℝ × ℝ) => ∫ t : ℝ in p.2.1..p.2.2, f p.1 t) := by
  have hp := interval_primitive_joint_continuous f hf
  have hc : Continuous (fun p : A × (ℝ × ℝ) =>
      (∫ t : ℝ in (0 : ℝ)..p.2.2, f p.1 t) - ∫ t : ℝ in (0 : ℝ)..p.2.1, f p.1 t) :=
    (hp.comp (continuous_fst.prodMk continuous_snd.snd)).sub
      (hp.comp (continuous_fst.prodMk continuous_snd.fst))
  refine hc.congr ?_
  intro p
  have hfc : Continuous (f p.1) := hf.comp (continuous_const.prodMk continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable (μ := volume) 0 p.2.1)
    (hfc.intervalIntegrable (μ := volume) p.2.1 p.2.2)
  linarith only [hadd]

/-- Actual first-jet compatibility and a jointly continuous second forcing
produce joint velocity continuity, including the endpoint. No continuity
of the velocity family in its parameter is assumed. -/
theorem velocity_family_joint_continuous {A : Type*} [TopologicalSpace A] {c : ℝ}
    (u v f : A → C(Iic c, ℝ))
    (hu : Continuous (fun p : A × Iic c => u p.1 p.2))
    (hf : Continuous (fun p : A × Iic c => f p.1 p.2))
    (hup : ∀ (a : A) (x : Iic c),
      HasDerivWithinAt (clamp (u a)) (v a x) (Iic c) (x : ℝ))
    (hvp : ∀ (a : A) (x : Iic c),
      HasDerivWithinAt (clamp (v a)) (f a x) (Iic c) (x : ℝ)) :
    Continuous (fun p : A × Iic c => v p.1 p.2) := by
  let shift : Iic c → Iic c := fun y =>
    ⟨(y : ℝ) - 1, by change (y : ℝ) - 1 ≤ c; linarith only [(show (y : ℝ) ≤ c from y.property)]⟩
  have hs : Continuous shift := (continuous_subtype_val.sub continuous_const).subtype_mk _
  have hprev : Continuous (fun p : A × Iic c => u p.1 (shift p.2)) :=
    hu.comp (continuous_fst.prodMk (hs.comp continuous_snd))
  let G : (A × Iic c) → ℝ → ℝ := fun p t =>
    (t - ((p.2 : ℝ) - 1)) * clamp (f p.1) t
  have hG : Continuous (fun z : (A × Iic c) × ℝ => G z.1 z.2) := by
    have hy : Continuous (fun z : (A × Iic c) × ℝ => (z.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hm : Continuous (fun z : (A × Iic c) × ℝ => (z.1.1, z.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have hfc := (clamp_family_joint_continuous f hf).comp hm
    exact (continuous_snd.sub (hy.sub continuous_const)).mul hfc
  have hy : Continuous (fun p : A × Iic c => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hint : Continuous (fun p : A × Iic c =>
      ∫ t : ℝ in ((p.2 : ℝ) - 1)..(p.2 : ℝ), G p t) :=
    (interval_integral_joint_continuous G hG).comp
      (continuous_id.prodMk ((hy.sub continuous_const).prodMk hy))
  have hc := (hu.sub hprev).add hint
  exact hc.congr (fun p =>
    (velocity_eq_backward_difference_plus_integral (u p.1) (v p.1) (f p.1)
      (hup p.1) (hvp p.1) p.2).symm)

end GiantVortex.LeftlineODEVelocityContinuityV1

end
