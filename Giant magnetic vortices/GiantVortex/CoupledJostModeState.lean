module

public import GiantVortex.CoupledJostModeFixedPoint
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reconstruction from one actual normalized BCF fixed point. Every integral
is a theorem-local realization. All analytic assertions are guarded by the
actual source ray; ordinary derivatives are asserted only in its interior. -/

public section

open MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ContDiff

namespace GiantVortex.CoupledJostModeState

open CoupledJostModeFixedPoint

/-- A literal, guarded property of a supplied BCF point. This does not select
or define a physical mode, nor assign meaning to a response below the ray. -/
@[expose] noncomputable def ClosedRayReconstruction {Y : ℝ}
    (d : CoupledJostOperator.Data Y) (j : Fin 2)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) : Prop :=
  let f := fun i => CoupledTailForcing.forcingAux Y d.r d.Q F i
  let R := fun i x => ∫ s : ℝ in Ici x,
    Real.sinh (d.m i * (s - x)) / d.m i * f i s
  let V := fun i x => -(∫ s : ℝ in Ici x, Real.cosh (d.m i * (s - x)) * f i s)
  let a := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun i x => a i * Real.exp (-d.m i * x) + R i x
  let v := fun i x => -(a i * d.m i) * Real.exp (-d.m i * x) + V i x
  let K := fun i x => d.m i ^ 2 * u i x +
    ∑ k : Fin 2, d.Q i k (projIci Y x) * u k x
  ∀ i : Fin 2,
    ContinuousOn (u i) (Ici Y) ∧
    ContinuousOn (v i) (Ici Y) ∧
    ContinuousOn (K i) (Ici Y) ∧
    ContDiffOn ℝ 2 (u i) (Ioi Y) ∧
    (∀ x : ℝ, Y < x → HasDerivAt (u i) (v i x) x ∧
      HasDerivAt (v i) (K i x) x) ∧
    (∀ (x : ℝ) (hx : Y ≤ x),
      IntegrableOn (fun s : ℝ => Real.sinh (d.m i * (s - x)) / d.m i * f i s) (Ici x) ∧
      IntegrableOn (fun s : ℝ => Real.cosh (d.m i * (s - x)) * f i s) (Ici x) ∧
      u i x = Real.exp (-d.r i * x) * F ⟨x, hx⟩ i ∧
      f i x = ∑ k : Fin 2, d.Q i k ⟨x, hx⟩ * u k x ∧
      |u i x - a i * Real.exp (-d.m i * x)| ≤
        (2 * d.M) * Real.exp (-(d.r i + d.σ) * x) /
          ((d.r i + d.σ) ^ 2 - d.m i ^ 2) ∧
      |v i x - (-(a i * d.m i) * Real.exp (-d.m i * x))| ≤
        (2 * d.M) * (d.r i + d.σ) * Real.exp (-(d.r i + d.σ) * x) /
          ((d.r i + d.σ) ^ 2 - d.m i ^ 2) ∧
      |K i x - a i * d.m i ^ 2 * Real.exp (-d.m i * x)| ≤
        (2 * d.M) * (d.r i + d.σ) ^ 2 * Real.exp (-(d.r i + d.σ) * x) /
          ((d.r i + d.σ) ^ 2 - d.m i ^ 2))

/-- Full-body characterization of the literal generic reconstruction property. -/
theorem closedRayReconstruction_iff {Y : ℝ}
    (d : CoupledJostOperator.Data Y) (j : Fin 2)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) :
    ClosedRayReconstruction d j F ↔
      let f := fun i => CoupledTailForcing.forcingAux Y d.r d.Q F i
      let R := fun i x => ∫ s : ℝ in Ici x,
        Real.sinh (d.m i * (s - x)) / d.m i * f i s
      let V := fun i x => -(∫ s : ℝ in Ici x, Real.cosh (d.m i * (s - x)) * f i s)
      let a := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
      let u := fun i x => a i * Real.exp (-d.m i * x) + R i x
      let v := fun i x => -(a i * d.m i) * Real.exp (-d.m i * x) + V i x
      let K := fun i x => d.m i ^ 2 * u i x +
        ∑ k : Fin 2, d.Q i k (projIci Y x) * u k x
      ∀ i : Fin 2,
        ContinuousOn (u i) (Ici Y) ∧
        ContinuousOn (v i) (Ici Y) ∧
        ContinuousOn (K i) (Ici Y) ∧
        ContDiffOn ℝ 2 (u i) (Ioi Y) ∧
        (∀ x : ℝ, Y < x → HasDerivAt (u i) (v i x) x ∧
          HasDerivAt (v i) (K i x) x) ∧
        (∀ (x : ℝ) (hx : Y ≤ x),
          IntegrableOn (fun s : ℝ => Real.sinh (d.m i * (s - x)) / d.m i * f i s) (Ici x) ∧
          IntegrableOn (fun s : ℝ => Real.cosh (d.m i * (s - x)) * f i s) (Ici x) ∧
          u i x = Real.exp (-d.r i * x) * F ⟨x, hx⟩ i ∧
          f i x = ∑ k : Fin 2, d.Q i k ⟨x, hx⟩ * u k x ∧
          |u i x - a i * Real.exp (-d.m i * x)| ≤
            (2 * d.M) * Real.exp (-(d.r i + d.σ) * x) /
              ((d.r i + d.σ) ^ 2 - d.m i ^ 2) ∧
          |v i x - (-(a i * d.m i) * Real.exp (-d.m i * x))| ≤
            (2 * d.M) * (d.r i + d.σ) * Real.exp (-(d.r i + d.σ) * x) /
              ((d.r i + d.σ) ^ 2 - d.m i ^ 2) ∧
          |K i x - a i * d.m i ^ 2 * Real.exp (-d.m i * x)| ≤
            (2 * d.M) * (d.r i + d.σ) ^ 2 * Real.exp (-(d.r i + d.σ) * x) /
              ((d.r i + d.σ) ^ 2 - d.m i ^ 2)) := Iff.rfl

/-- The actual row bound and produced norm-two bound sharpen the forcing. -/
theorem forcing_bound_two {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (hF : ‖F‖ ≤ 2) (i : Fin 2)
    (x : ℝ) (hx : Y ≤ x) :
    |CoupledTailForcing.forcingAux Y d.r d.Q F i x| ≤
      (2 * d.M) * Real.exp (-(d.r i + d.σ) * x) := by
  calc
    _ ≤ d.M * ‖F‖ * Real.exp (-(d.r i + d.σ) * x) :=
      CoupledTailForcing.abs_forcingAux_le d.row_bound F i x hx
    _ ≤ (2 * d.M) * Real.exp (-(d.r i + d.σ) * x) := by
      have h := mul_le_mul_of_nonneg_left hF d.M_nonneg
      calc
        d.M * ‖F‖ * Real.exp (-(d.r i + d.σ) * x) ≤
            (d.M * 2) * Real.exp (-(d.r i + d.σ) * x) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
        _ = _ := by ring

/-- Evaluation of the actual affine equation gives the exact normalized
position, on every point of the closed ray. -/
theorem weighted_identity {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (j : Fin 2) (hr : d.r j = d.m j)
    (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (hF : F = homogeneous Y j + CoupledJostOperator.operator d F)
    (y : Ici Y) (i : Fin 2) :
    (if i = j then (1 : ℝ) else 0) * Real.exp (-d.m i * (y : ℝ)) +
      (∫ s : ℝ in Ici (y : ℝ), Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
        CoupledTailForcing.forcingAux Y d.r d.Q F i s) =
      Real.exp (-d.r i * (y : ℝ)) * F y i := by
  classical
  have heq := congrArg (fun G : Ici Y →ᵇ (Fin 2 → ℝ) => G y i) hF
  change F y i = homogeneous Y j y i + CoupledJostOperator.operator d F y i at heq
  rw [homogeneous_apply, CoupledJostOperator.operator_apply] at heq
  have hExp : Real.exp (-d.r i * (y : ℝ)) * Real.exp (d.r i * (y : ℝ)) = 1 := by
    rw [← Real.exp_add]
    have hzero : -d.r i * (y : ℝ) + d.r i * (y : ℝ) = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hLead : (if i = j then (1 : ℝ) else 0) * Real.exp (-d.m i * (y : ℝ)) =
      Real.exp (-d.r i * (y : ℝ)) * (if i = j then (1 : ℝ) else 0) := by
    by_cases hij : i = j
    · subst i
      simp [hr]
    · simp [hij]
  rw [hLead, heq, mul_add, ← mul_assoc, hExp, one_mul]

/-- The reconstructed position gives exactly the same forcing, including at
the cutoff. This is an identity produced from the fixed-point equation. -/
theorem forcing_identity {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (j : Fin 2) (hr : d.r j = d.m j)
    (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (hF : F = homogeneous Y j + CoupledJostOperator.operator d F) (i : Fin 2) :
    let R := fun i x => ∫ s : ℝ in Ici x,
      Real.sinh (d.m i * (s - x)) / d.m i *
        CoupledTailForcing.forcingAux Y d.r d.Q F i s
    let u := fun i x => (if i = j then (1 : ℝ) else 0) * Real.exp (-d.m i * x) + R i x
    ∀ (x : ℝ) (hx : Y ≤ x),
      CoupledTailForcing.forcingAux Y d.r d.Q F i x =
        ∑ k : Fin 2, d.Q i k ⟨x, hx⟩ * u k x := by
  dsimp only
  intro x hx
  rw [CoupledTailForcing.forcingAux_eq Y d.r d.Q F i x hx]
  unfold CoupledTailForcing.forcing
  apply Finset.sum_congr rfl
  intro k _
  rw [weighted_identity d j hr F hF ⟨x, hx⟩ k]
  ring

/-- The actual normalized fixed point produces all closed-ray jets,
interior calculus and quantitative errors in the full literal property. -/
theorem reconstruction_of_fixedPoint {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (j : Fin 2) (hr : d.r j = d.m j)
    (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (hF : F = homogeneous Y j + CoupledJostOperator.operator d F)
    (hnorm : ‖F‖ ≤ 2) : ClosedRayReconstruction d j F := by
  classical
  let f := fun i => CoupledTailForcing.forcingAux Y d.r d.Q F i
  let R := fun i x => ∫ s : ℝ in Ici x,
    Real.sinh (d.m i * (s - x)) / d.m i * f i s
  let V := fun i x => -(∫ s : ℝ in Ici x, Real.cosh (d.m i * (s - x)) * f i s)
  let a := fun i : Fin 2 => if i = j then (1 : ℝ) else 0
  let u := fun i x => a i * Real.exp (-d.m i * x) + R i x
  let v := fun i x => -(a i * d.m i) * Real.exp (-d.m i * x) + V i x
  let K := fun i x => d.m i ^ 2 * u i x +
    ∑ k : Fin 2, d.Q i k (projIci Y x) * u k x
  have hM : 0 ≤ 2 * d.M := mul_nonneg (by norm_num) d.M_nonneg
  have hp (i : Fin 2) : d.m i < d.r i + d.σ := by
    linarith [d.weight_ge i, d.gain_pos]
  have hCont (i : Fin 2) : ContinuousOn (f i) (Ici Y) :=
    (CoupledTailForcing.continuous_forcingAux Y d.r d.Q F i).continuousOn
  have hBound (i : Fin 2) : ∀ x ∈ Ici Y,
      |f i x| ≤ (2 * d.M) * Real.exp (-(d.r i + d.σ) * x) :=
    fun x hx => forcing_bound_two d F hnorm i x hx
  have hForce (i : Fin 2) (x : ℝ) (hx : Y ≤ x) :
      f i x = ∑ k : Fin 2, d.Q i k ⟨x, hx⟩ * u k x :=
    forcing_identity d j hr F hF i x hx
  have hK (i : Fin 2) (x : ℝ) (hx : Y ≤ x) :
      K i x = d.m i ^ 2 * u i x + f i x := by
    dsimp only [K]
    rw [projIci_of_mem (a := Y) (x := x) hx, hForce i x hx]
  change ∀ i : Fin 2,
    ContinuousOn (u i) (Ici Y) ∧ ContinuousOn (v i) (Ici Y) ∧
      ContinuousOn (K i) (Ici Y) ∧ ContDiffOn ℝ 2 (u i) (Ioi Y) ∧
      (∀ x : ℝ, Y < x → HasDerivAt (u i) (v i x) x ∧
        HasDerivAt (v i) (K i x) x) ∧ _
  intro i
  have hc : ContinuousOn (R i) (Ici Y) ∧ ContinuousOn (V i) (Ici Y) ∧
      ContinuousOn (fun x => d.m i ^ 2 * R i x + f i x) (Ici Y) :=
    RightGreenResponse.right_response_endpoint_jets
      (d.rate_pos i) (hp i) hM (hCont i) (hBound i)
  have hRtwo : ContDiffOn ℝ 2 (R i) (Ioi Y) :=
    RightGreenResponse.right_response_contDiffOn_two
      (d.rate_pos i) (hp i) hM (hCont i) (hBound i)
  have hd : ∀ x : ℝ, Y < x → HasDerivAt (R i) (V i x) x ∧
      HasDerivAt (V i) (d.m i ^ 2 * R i x + f i x) x :=
    RightGreenResponse.right_response_differential
      (d.rate_pos i) (hp i) hM (hCont i) (hBound i)
  have hb : ∀ (x : ℝ), Y ≤ x →
      IntegrableOn (fun s : ℝ => Real.sinh (d.m i * (s - x)) / d.m i * f i s) (Ici x) ∧
      IntegrableOn (fun s : ℝ => Real.cosh (d.m i * (s - x)) * f i s) (Ici x) ∧
      |R i x| ≤ (2 * d.M) * Real.exp (-(d.r i + d.σ) * x) /
        ((d.r i + d.σ) ^ 2 - d.m i ^ 2) ∧
      |V i x| ≤ (2 * d.M) * (d.r i + d.σ) * Real.exp (-(d.r i + d.σ) * x) /
        ((d.r i + d.σ) ^ 2 - d.m i ^ 2) ∧
      |d.m i ^ 2 * R i x + f i x| ≤
        (2 * d.M) * (d.r i + d.σ) ^ 2 * Real.exp (-(d.r i + d.σ) * x) /
          ((d.r i + d.σ) ^ 2 - d.m i ^ 2) :=
    RightGreenResponse.right_response_bounds
      (d.rate_pos i) (hp i) hM (hCont i) (hBound i)
  have hcu : ContinuousOn (u i) (Ici Y) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => a i * Real.exp (-d.m i * x)) (Ici Y)).add hc.1
  have hcv : ContinuousOn (v i) (Ici Y) :=
    (by fun_prop : ContinuousOn
      (fun x : ℝ => -(a i * d.m i) * Real.exp (-d.m i * x)) (Ici Y)).add hc.2.1
  have hcK : ContinuousOn (K i) (Ici Y) :=
    ((continuousOn_const.mul hcu).add (hCont i)).congr (hK i)
  have hcu2 : ContDiffOn ℝ 2 (u i) (Ioi Y) :=
    (by fun_prop : ContDiffOn ℝ 2
      (fun x : ℝ => a i * Real.exp (-d.m i * x)) (Ioi Y)).add hRtwo
  refine ⟨hcu, hcv, hcK, hcu2, ?_, ?_⟩
  · intro x hx
    have he : HasDerivAt (fun z : ℝ => Real.exp (-d.m i * z))
        (Real.exp (-d.m i * x) * -d.m i) x := by
      simpa using ((hasDerivAt_id x).const_mul (-d.m i)).exp
    have hu : HasDerivAt (u i) (v i x) x := by
      convert (he.const_mul (a i)).add (hd x hx).1 using 1
      dsimp only [v]
      ring
    have hv : HasDerivAt (v i) (K i x) x := by
      convert (he.const_mul (-(a i * d.m i))).add (hd x hx).2 using 1
      rw [hK i x hx.le]
      dsimp only [u]
      ring
    exact ⟨hu, hv⟩
  · intro x hx
    have hb' := hb x hx
    have hu := weighted_identity d j hr F hF ⟨x, hx⟩ i
    have hErr : K i x - a i * d.m i ^ 2 * Real.exp (-d.m i * x) =
        d.m i ^ 2 * R i x + f i x := by
      rw [hK i x hx]
      dsimp only [u]
      ring
    refine ⟨hb'.1, hb'.2.1, hu, hForce i x hx, ?_, ?_, ?_⟩
    · simpa only [u, add_sub_cancel_left] using hb'.2.2.1
    · simpa only [v, add_sub_cancel_left] using hb'.2.2.2.1
    · rw [hErr]
      exact hb'.2.2.2.2

/-- A genuinely produced single witness, with raw fixed-point uniqueness
retained separately from every reconstruction or asymptotic property. -/
theorem exists_normalized_mode {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (j : Fin 2) (hr : d.r j = d.m j)
    (hL : ‖CoupledJostOperator.operator d‖ ≤ (1 / 2 : ℝ)) :
    ∃ F : Ici Y →ᵇ (Fin 2 → ℝ),
      F = homogeneous Y j + CoupledJostOperator.operator d F ∧
      (∀ G : Ici Y →ᵇ (Fin 2 → ℝ),
        G = homogeneous Y j + CoupledJostOperator.operator d G → G = F) ∧
      ‖F‖ ≤ 2 ∧ ClosedRayReconstruction d j F := by
  obtain ⟨F, hF, hUnique, hnorm⟩ := exists_normalized_fixedPoint d j hL
  exact ⟨F, hF, hUnique, hnorm, reconstruction_of_fixedPoint d j hr F hF hnorm⟩

/-- The literal scalar bound can supply the actual operator smallness. -/
theorem exists_normalized_mode_of_bound {Y : ℝ} (d : CoupledJostOperator.Data Y)
    (j : Fin 2) (hr : d.r j = d.m j) (hB : CoupledJostOperator.bound d ≤ (1 / 2 : ℝ)) :
    ∃ F : Ici Y →ᵇ (Fin 2 → ℝ),
      F = homogeneous Y j + CoupledJostOperator.operator d F ∧
      (∀ G : Ici Y →ᵇ (Fin 2 → ℝ),
        G = homogeneous Y j + CoupledJostOperator.operator d G → G = F) ∧
      ‖F‖ ≤ 2 ∧ ClosedRayReconstruction d j F :=
  exists_normalized_mode d j hr ((CoupledJostOperator.norm_operator_le d).trans hB)

end GiantVortex.CoupledJostModeState

end
