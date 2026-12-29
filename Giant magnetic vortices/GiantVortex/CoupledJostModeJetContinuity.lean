module

public import GiantVortex.CoupledJostCoshContinuity
public import GiantVortex.CoupledJostModeState
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual joint, fixed-time and compact-window jets of one raw normalized
fixed-point family. No physical mode is publicly selected or defined. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators BoundedContinuousFunction Topology

namespace GiantVortex.CoupledJostModeJetContinuity

open CoupledJostKernel CoupledJostModeFixedPoint CoupledJostFixedPointContinuity

variable {A : Type*} [MetricSpace A] {Y : ℝ}

/-- A complete literal property of the supplied family; all physical
interpretations are restricted to the actual typed ray or its interior. -/
@[expose] noncomputable def JointRayJets
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ))) : Prop :=
  let f := fun a i => CoupledTailForcing.forcingAux Y (d a).r (d a).Q (F a) i
  let R := fun a i x => ∫ s : ℝ in Ici x,
    Real.sinh ((d a).m i * (s - x)) / (d a).m i * f a i s
  let V := fun a i x => -(∫ s : ℝ in Ici x, Real.cosh ((d a).m i * (s - x)) * f a i s)
  let c := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun a i x => c i * Real.exp (-(d a).m i * x) + R a i x
  let v := fun a i x => -(c i * (d a).m i) * Real.exp (-(d a).m i * x) + V a i x
  let K := fun a i x => (d a).m i ^ 2 * u a i x +
    ∑ k : Fin 2, (d a).Q i k (projIci Y x) * u a k x
  (∀ a : A, CoupledJostModeState.ClosedRayReconstruction (d a) j (F a)) ∧
  ∀ i : Fin 2,
    Continuous (fun z : A × Ici Y => u z.1 i (z.2 : ℝ)) ∧
    Continuous (fun z : A × Ici Y => v z.1 i (z.2 : ℝ)) ∧
    Continuous (fun z : A × Ici Y => K z.1 i (z.2 : ℝ))

/-- Full-body characterization of the supplied-family jet property. -/
theorem jointRayJets_iff
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ))) :
    JointRayJets d j F ↔
      let f := fun a i => CoupledTailForcing.forcingAux Y (d a).r (d a).Q (F a) i
      let R := fun a i x => ∫ s : ℝ in Ici x,
        Real.sinh ((d a).m i * (s - x)) / (d a).m i * f a i s
      let V := fun a i x => -(∫ s : ℝ in Ici x, Real.cosh ((d a).m i * (s - x)) * f a i s)
      let c := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
      let u := fun a i x => c i * Real.exp (-(d a).m i * x) + R a i x
      let v := fun a i x => -(c i * (d a).m i) * Real.exp (-(d a).m i * x) + V a i x
      let K := fun a i x => (d a).m i ^ 2 * u a i x +
        ∑ k : Fin 2, (d a).Q i k (projIci Y x) * u a k x
      (∀ a : A, CoupledJostModeState.ClosedRayReconstruction (d a) j (F a)) ∧
      ∀ i : Fin 2,
        Continuous (fun z : A × Ici Y => u z.1 i (z.2 : ℝ)) ∧
        Continuous (fun z : A × Ici Y => v z.1 i (z.2 : ℝ)) ∧
        Continuous (fun z : A × Ici Y => K z.1 i (z.2 : ℝ)) := Iff.rfl

/-- Actual raw fixed-point equations and the accepted common family data
produce the entire joint closed-ray property, including actual interior ODEs. -/
theorem joint_ray_jets {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ)))
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hFix : ∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a))
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2))
    (hMatch : ∀ a : A, (d a).r j = (d a).m j) : JointRayJets d j F := by
  let f := fun a i => CoupledTailForcing.forcingAux Y (d a).r (d a).Q (F a) i
  let R := fun a i x => ∫ s : ℝ in Ici x,
    Real.sinh ((d a).m i * (s - x)) / (d a).m i * f a i s
  let V := fun a i x => -(∫ s : ℝ in Ici x, Real.cosh ((d a).m i * (s - x)) * f a i s)
  let c := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun a i x => c i * Real.exp (-(d a).m i * x) + R a i x
  let v := fun a i x => -(c i * (d a).m i) * Real.exp (-(d a).m i * x) + V a i x
  let K := fun a i x => (d a).m i ^ 2 * u a i x +
    ∑ k : Fin 2, (d a).Q i k (projIci Y x) * u a k x
  have hn := norm_family_le_two d j F hL hFix
  have hF := continuous_family d j F hL hFix hσ hM hmStar hσd hMd hmLower hm hr hQ
  have hRec (a : A) : CoupledJostModeState.ClosedRayReconstruction (d a) j (F a) :=
    CoupledJostModeState.reconstruction_of_fixedPoint (d a) j (hMatch a) (F a) (hFix a) (hn a)
  have hx : Continuous (fun z : A × Ici Y => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hEval : Continuous (fun z : A × Ici Y => F z.1 z.2) :=
    continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)
  have huEq (i : Fin 2) (z : A × Ici Y) :
      u z.1 i (z.2 : ℝ) = Real.exp (-(d z.1).r i * (z.2 : ℝ)) * F z.1 z.2 i := by
    exact CoupledJostModeState.weighted_identity (d z.1) j (hMatch z.1)
      (F z.1) (hFix z.1) z.2 i
  have hu (i : Fin 2) : Continuous (fun z : A × Ici Y => u z.1 i (z.2 : ℝ)) :=
    (((((hr i).comp continuous_fst).neg.mul hx).rexp).mul
      ((continuous_apply i).comp hEval)).congr (fun z => (huEq i z).symm)
  change (∀ a : A, CoupledJostModeState.ClosedRayReconstruction (d a) j (F a)) ∧
    ∀ i : Fin 2,
      Continuous (fun z : A × Ici Y => u z.1 i (z.2 : ℝ)) ∧
      Continuous (fun z : A × Ici Y => v z.1 i (z.2 : ℝ)) ∧
      Continuous (fun z : A × Ici Y => K z.1 i (z.2 : ℝ))
  refine ⟨hRec, ?_⟩
  intro i
  let I : A × Ici Y → ℝ := fun z => ∫ t : ℝ in Ici 0,
    ∑ k : Fin 2, coshKernel (d z.1) i k z.2 (projIci 0 t) *
      F z.1 (projIci Y ((z.2 : ℝ) + t)) k
  have hI : Continuous I := CoupledJostCoshContinuity.continuous_normalized_cosh_integral
    d j F hL hFix hσ hM hmStar hσd hMd hmLower hm hr hQ i
  have hvEq (z : A × Ici Y) :
      V z.1 i (z.2 : ℝ) = -Real.exp (-(d z.1).r i * (z.2 : ℝ)) * I z := by
    have hRep := (velocity_kernel_formula (d z.1) (F z.1) z.2 i).2
    change Real.exp ((d z.1).r i * (z.2 : ℝ)) * V z.1 i (z.2 : ℝ) = -I z at hRep
    have hInv : Real.exp (-(d z.1).r i * (z.2 : ℝ)) *
        Real.exp ((d z.1).r i * (z.2 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(d z.1).r i * (z.2 : ℝ) + (d z.1).r i * (z.2 : ℝ) = 0 := by ring
      rw [hzero, Real.exp_zero]
    have h := congrArg (fun w : ℝ => Real.exp (-(d z.1).r i * (z.2 : ℝ)) * w) hRep
    rw [← mul_assoc, hInv, one_mul] at h
    simpa only [mul_neg, neg_mul] using h
  have hV : Continuous (fun z : A × Ici Y => V z.1 i (z.2 : ℝ)) :=
    (((((hr i).comp continuous_fst).neg.mul hx).rexp).neg.mul hI).congr
      (fun z => (hvEq z).symm)
  have hm' := (hm i).comp (continuous_fst : Continuous (Prod.fst : A × Ici Y → A))
  have hv : Continuous (fun z : A × Ici Y => v z.1 i (z.2 : ℝ)) :=
    (((continuous_const.mul hm').neg.mul ((hm'.neg.mul hx).rexp)).add hV)
  have hSum : Continuous (fun z : A × Ici Y =>
      ∑ k : Fin 2, (d z.1).Q i k z.2 * u z.1 k (z.2 : ℝ)) := by
    apply continuous_finsetSum
    intro k _
    exact (hQ i k).mul (hu k)
  have hKold : Continuous (fun z : A × Ici Y =>
      (d z.1).m i ^ 2 * u z.1 i (z.2 : ℝ) +
        ∑ k : Fin 2, (d z.1).Q i k z.2 * u z.1 k (z.2 : ℝ)) :=
    ((hm'.pow 2).mul (hu i)).add hSum
  have hKEq (z : A × Ici Y) : K z.1 i (z.2 : ℝ) =
      (d z.1).m i ^ 2 * u z.1 i (z.2 : ℝ) +
        ∑ k : Fin 2, (d z.1).Q i k z.2 * u z.1 k (z.2 : ℝ) := by
    dsimp only [K]
    rw [projIci_of_mem (a := Y) (x := (z.2 : ℝ)) z.2.property]
  exact ⟨hu i, hv, hKold.congr (fun z => (hKEq z).symm)⟩

/-- Every fixed genuine ray point has a continuous actual physical
four-state jet and continuous curvature, for the same supplied raw family. -/
theorem fixed_time_state_continuity {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ)))
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hFix : ∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a))
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2))
    (hMatch : ∀ a : A, (d a).r j = (d a).m j) (x : Ici Y) :
  let f := fun a i => CoupledTailForcing.forcingAux Y (d a).r (d a).Q (F a) i
  let R := fun a i x => ∫ s : ℝ in Ici x,
    Real.sinh ((d a).m i * (s - x)) / (d a).m i * f a i s
  let V := fun a i x => -(∫ s : ℝ in Ici x, Real.cosh ((d a).m i * (s - x)) * f a i s)
  let c := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun a i x => c i * Real.exp (-(d a).m i * x) + R a i x
  let v := fun a i x => -(c i * (d a).m i) * Real.exp (-(d a).m i * x) + V a i x
  let K := fun a i x => (d a).m i ^ 2 * u a i x +
    ∑ k : Fin 2, (d a).Q i k (projIci Y x) * u a k x
  Continuous (fun a : A =>
    ![u a 0 (x : ℝ), u a 1 (x : ℝ), v a 0 (x : ℝ), v a 1 (x : ℝ)]) ∧
  Continuous (fun a : A => ![K a 0 (x : ℝ), K a 1 (x : ℝ)]) := by
  let f := fun a i => CoupledTailForcing.forcingAux Y (d a).r (d a).Q (F a) i
  let R := fun a i x => ∫ s : ℝ in Ici x,
    Real.sinh ((d a).m i * (s - x)) / (d a).m i * f a i s
  let V := fun a i x => -(∫ s : ℝ in Ici x, Real.cosh ((d a).m i * (s - x)) * f a i s)
  let c := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun a i x => c i * Real.exp (-(d a).m i * x) + R a i x
  let v := fun a i x => -(c i * (d a).m i) * Real.exp (-(d a).m i * x) + V a i x
  let K := fun a i x => (d a).m i ^ 2 * u a i x +
    ∑ k : Fin 2, (d a).Q i k (projIci Y x) * u a k x
  have hJ := joint_ray_jets d j F hL hFix hσ hM hmStar hσd hMd hmLower hm hr hQ hMatch
  change (∀ a : A, CoupledJostModeState.ClosedRayReconstruction (d a) j (F a)) ∧
    ∀ i : Fin 2,
      Continuous (fun z : A × Ici Y => u z.1 i (z.2 : ℝ)) ∧
      Continuous (fun z : A × Ici Y => v z.1 i (z.2 : ℝ)) ∧
      Continuous (fun z : A × Ici Y => K z.1 i (z.2 : ℝ)) at hJ
  constructor
  · apply continuous_pi
    intro k
    fin_cases k
    · exact ((hJ.2 0).1).comp (continuous_id.prodMk continuous_const)
    · exact ((hJ.2 1).1).comp (continuous_id.prodMk continuous_const)
    · exact ((hJ.2 0).2.1).comp (continuous_id.prodMk continuous_const)
    · exact ((hJ.2 1).2.1).comp (continuous_id.prodMk continuous_const)
  · apply continuous_pi
    intro k
    fin_cases k
    · exact ((hJ.2 0).2.2).comp (continuous_id.prodMk continuous_const)
    · exact ((hJ.2 1).2.2).comp (continuous_id.prodMk continuous_const)

/-- A single parameter radius precedes every point of a compact ray window,
controlling both channels and all three actual jet levels. -/
theorem finite_window_jet_continuity {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (F : A → (Ici Y →ᵇ (Fin 2 → ℝ)))
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hFix : ∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a))
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2))
    (hMatch : ∀ a : A, (d a).r j = (d a).m j) (b : A) (T : ℝ) (_hYT : Y ≤ T) (ε : ℝ) (hε : 0 < ε) :
  let f := fun a i => CoupledTailForcing.forcingAux Y (d a).r (d a).Q (F a) i
  let R := fun a i x => ∫ s : ℝ in Ici x,
    Real.sinh ((d a).m i * (s - x)) / (d a).m i * f a i s
  let V := fun a i x => -(∫ s : ℝ in Ici x, Real.cosh ((d a).m i * (s - x)) * f a i s)
  let c := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun a i x => c i * Real.exp (-(d a).m i * x) + R a i x
  let v := fun a i x => -(c i * (d a).m i) * Real.exp (-(d a).m i * x) + V a i x
  let K := fun a i x => (d a).m i ^ 2 * u a i x +
    ∑ k : Fin 2, (d a).Q i k (projIci Y x) * u a k x
  ∃ δ : ℝ, 0 < δ ∧ ∀ a : A, dist a b < δ →
    ∀ x ∈ Icc Y T, ∀ i : Fin 2,
      |u a i x - u b i x| < ε ∧ |v a i x - v b i x| < ε ∧ |K a i x - K b i x| < ε := by
  let f := fun a i => CoupledTailForcing.forcingAux Y (d a).r (d a).Q (F a) i
  let R := fun a i x => ∫ s : ℝ in Ici x,
    Real.sinh ((d a).m i * (s - x)) / (d a).m i * f a i s
  let V := fun a i x => -(∫ s : ℝ in Ici x, Real.cosh ((d a).m i * (s - x)) * f a i s)
  let c := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun a i x => c i * Real.exp (-(d a).m i * x) + R a i x
  let v := fun a i x => -(c i * (d a).m i) * Real.exp (-(d a).m i * x) + V a i x
  let K := fun a i x => (d a).m i ^ 2 * u a i x +
    ∑ k : Fin 2, (d a).Q i k (projIci Y x) * u a k x
  have hJ := joint_ray_jets d j F hL hFix hσ hM hmStar hσd hMd hmLower hm hr hQ hMatch
  change (∀ a : A, CoupledJostModeState.ClosedRayReconstruction (d a) j (F a)) ∧
    ∀ i : Fin 2,
      Continuous (fun z : A × Ici Y => u z.1 i (z.2 : ℝ)) ∧
      Continuous (fun z : A × Ici Y => v z.1 i (z.2 : ℝ)) ∧
      Continuous (fun z : A × Ici Y => K z.1 i (z.2 : ℝ)) at hJ
  let q : A → ℝ → (Fin 6 → ℝ) := fun a x =>
    ![u a 0 (projIci Y x : ℝ), u a 1 (projIci Y x : ℝ),
      v a 0 (projIci Y x : ℝ), v a 1 (projIci Y x : ℝ),
      K a 0 (projIci Y x : ℝ), K a 1 (projIci Y x : ℝ)]
  have hProj : Continuous (projIci Y : ℝ → Ici Y) :=
    (continuous_const.max continuous_id).subtype_mk (fun x => le_max_left Y x)
  have hMap : Continuous (fun z : A × ℝ => (z.1, projIci Y z.2)) :=
    continuous_fst.prodMk (hProj.comp continuous_snd)
  have hq : Continuous q.uncurry := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact ((hJ.2 0).1).comp hMap
    · exact ((hJ.2 1).1).comp hMap
    · exact ((hJ.2 0).2.1).comp hMap
    · exact ((hJ.2 1).2.1).comp hMap
    · exact ((hJ.2 0).2.2).comp hMap
    · exact ((hJ.2 1).2.2).comp hMap
  obtain ⟨s, hs, hsmall⟩ := (isCompact_Icc : IsCompact (Icc Y T)).mem_uniformity_of_prod
    (s := (univ : Set A)) (f := q) hq.continuousOn (mem_univ b)
    (Metric.dist_mem_uniformity hε)
  have hs' : s ∈ 𝓝 b := by simpa only [nhdsWithin_univ] using hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs'
  refine ⟨δ, hδ, ?_⟩
  intro a ha x hx
  have h := hsmall a (hball (Metric.mem_ball.mpr ha)) x hx
  change dist (q a x) (q b x) < ε at h
  rw [dist_eq_norm (q a x) (q b x)] at h
  have hCoord (k : Fin 6) : |q a x k - q b x k| < ε := by
    have hk := (norm_le_pi_norm (q a x - q b x) k).trans_lt h
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hk
  have hproj : projIci Y x = (⟨x, hx.1⟩ : Ici Y) := projIci_of_mem (a := Y) hx.1
  change ∀ i : Fin 2, |u a i x - u b i x| < ε ∧ |v a i x - v b i x| < ε ∧ |K a i x - K b i x| < ε
  rw [Fin.forall_fin_two]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · have hentry := hCoord 0
      change |u a 0 (projIci Y x : ℝ) - u b 0 (projIci Y x : ℝ)| < ε at hentry
      simpa only [hproj] using hentry
    · have hentry := hCoord 2
      change |v a 0 (projIci Y x : ℝ) - v b 0 (projIci Y x : ℝ)| < ε at hentry
      simpa only [hproj] using hentry
    · have hentry := hCoord 4
      change |K a 0 (projIci Y x : ℝ) - K b 0 (projIci Y x : ℝ)| < ε at hentry
      simpa only [hproj] using hentry
  · refine ⟨?_, ?_, ?_⟩
    · have hentry := hCoord 1
      change |u a 1 (projIci Y x : ℝ) - u b 1 (projIci Y x : ℝ)| < ε at hentry
      simpa only [hproj] using hentry
    · have hentry := hCoord 3
      change |v a 1 (projIci Y x : ℝ) - v b 1 (projIci Y x : ℝ)| < ε at hentry
      simpa only [hproj] using hentry
    · have hentry := hCoord 5
      change |K a 1 (projIci Y x : ℝ) - K b 1 (projIci Y x : ℝ)| < ε at hentry
      simpa only [hproj] using hentry

/-- An actual existential family with raw uniqueness, norm, continuity and
all joint jets for that same witness; no public physical mode is selected. -/
theorem exists_joint_ray_jets_family {σ M mStar : ℝ}
    (d : A → CoupledJostOperator.Data Y) (j : Fin 2)
    (hL : ∀ a : A, ‖CoupledJostOperator.operator (d a)‖ ≤ (1 / 2 : ℝ))
    (hσ : 0 < σ) (hM : 0 ≤ M) (hmStar : 0 < mStar)
    (hσd : ∀ a : A, (d a).σ = σ) (hMd : ∀ a : A, (d a).M = M)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hr : ∀ i : Fin 2, Continuous (fun a => (d a).r i))
    (hQ : ∀ i k : Fin 2, Continuous (fun z : A × Ici Y => (d z.1).Q i k z.2))
    (hMatch : ∀ a : A, (d a).r j = (d a).m j) :
    ∃ F : A → (Ici Y →ᵇ (Fin 2 → ℝ)),
      (∀ a : A, F a = homogeneous Y j + CoupledJostOperator.operator (d a) (F a)) ∧
      (∀ (a : A) (G : Ici Y →ᵇ (Fin 2 → ℝ)),
        G = homogeneous Y j + CoupledJostOperator.operator (d a) G → G = F a) ∧
      (∀ a : A, ‖F a‖ ≤ 2) ∧ Continuous F ∧ JointRayJets d j F := by
  obtain ⟨F, hFix, hUnique, hn, hF⟩ := exists_continuous_family d j hL
    hσ hM hmStar hσd hMd hmLower hm hr hQ
  exact ⟨F, hFix, hUnique, hn, hF, joint_ray_jets
    d j F hL hFix hσ hM hmStar hσd hMd hmLower hm hr hQ hMatch⟩

end GiantVortex.CoupledJostModeJetContinuity

end
