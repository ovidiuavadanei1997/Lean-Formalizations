module

public import GiantVortex.InterfaceCoarseRawCurve
public import GiantVortex.InterfaceCoarseDataDeriv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Source-only continuous inversion of the entire raw ray class. One
cutoff is chosen before all parameters and later initial cutoffs. Only the
initial stable trace is needed to transport continuity of an arbitrary raw
family; neither a topology on dependent raw spaces nor output continuity is
assumed. -/

public section

open Set
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.InterfaceCoarseRawContinuity

open InterfaceJacobiRawRay InterfaceJacobiRawTrace InterfaceSpectralRates
open PositiveSpectralCoordinates InterfaceJacobiConjugation

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "S2" => (Fin 2 → ℝ)

/-- Actual source coefficients and the whole raw classification produce
the SAME continuous affine points and literal physical curves. All Data,
smallness and continuity information is an output, never a source premise.
The inverse equivalence quantifies over every original raw competitor. -/
theorem exists_uniform_continuous_raw_inverse
    (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ Ycont : ℝ, 1 ≤ Ycont ∧ ∀ S : ℝ, Ycont ≤ S →
      ∃ μ : ℝ, ∃ d : J → CoarseLP.Data S,
      ∃ F : J × S2 → (Ici S →ᵇ E), ∃ Z : (β : J) → S2 → rawRay (β : P) S,
        0 < μ ∧
        (∀ β : J, (d β).m = mass (β : P) ∧ (d β).μ = μ ∧
          (d β).R = conjugatedRemainder (β : P)) ∧
        (∀ β : J, CoarseLP.bound (d β) ≤ (1 / 2 : ℝ)) ∧
        (∀ p : J × S2, F p = CoarseLP.homogeneous (d p.1) p.2 +
          CoarseLP.linearPart (d p.1) (F p)) ∧
        (∀ (p : J × S2) (V : Ici S →ᵇ E),
          V = CoarseLP.homogeneous (d p.1) p.2 + CoarseLP.linearPart (d p.1) V →
          V = F p) ∧
        (∀ p : J × S2, ‖F p‖ ≤ 2 * ‖p.2‖) ∧ Continuous F ∧
        (∀ (β : J) (u : S2) (y : Ici S),
          (Z β u).val y = basis (rates (β : P))
            (Real.exp (-μ * ((y : ℝ) - S)) • F (β, u) y)) ∧
        (∀ (β : J) (u : S2), stableTrace (β : P) S (Z β u) = u) ∧
        (∀ (β : J) (u : S2) (W : rawRay (β : P) S),
          Z β u = W ↔ stableTrace (β : P) S W = u) ∧
        Continuous (fun p : (J × S2) × Ici S => (Z p.1.1 p.1.2).val p.2) := by
  classical
  obtain ⟨mStar, γ, C, YLP, hmStar, hμ, hγ, hC, hYLP,
    d, heq, hmass, hbound, _, _hJoint⟩ :=
      InterfaceCoarseDataDeriv.exists_uniform_source_data J hJ
  obtain ⟨Yraw, hYraw, hbij⟩ := exists_uniform_bijective_stableTrace J hJ
  let Ycont : ℝ := max YLP Yraw
  refine ⟨Ycont, hYLP.trans (le_max_left _ _), ?_⟩
  intro S hS
  let Yd : Ici YLP := ⟨S, (le_max_left YLP Yraw).trans hS⟩
  let dS : J → CoarseLP.Data S := fun β => d Yd β
  have he (β : J) :
      (dS β).m = mass (β : P) ∧ (dS β).μ = mStar / 2 ∧
      (dS β).γ = γ ∧ (dS β).C = C ∧
      (dS β).R = conjugatedRemainder (β : P) := heq Yd β
  have hB (β : J) : CoarseLP.bound (dS β) ≤ (1 / 2 : ℝ) :=
    (hbound Yd β).1.trans (hbound Yd β).2.1
  have hm : ∀ i : Fin 2, Continuous (fun β : J => (dS β).m i) := by
    intro i
    have heM : (fun β : J => (dS β).m i) =
        (fun β : J => mass (β : P) i) := funext (fun β => congrFun (he β).1 i)
    rw [heM]
    exact (continuous_apply i).comp (continuous_mass.comp continuous_subtype_val)
  have hR : Continuous (fun z : J × Ici S => (dS z.1).R (z.2 : ℝ)) := by
    have hEmbed : Continuous (fun z : J × Ici S => (z.1, (z.2 : ℝ))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hFull := joint_continuous_conjugatedRemainder J hJ
    have h := hFull.comp hEmbed
    have heR : (fun z : J × Ici S => (dS z.1).R (z.2 : ℝ)) =
        (fun z : J × Ici S => conjugatedRemainder (z.1 : P) (z.2 : ℝ)) := by
      funext z
      exact congrArg (fun A : ℝ → E →L[ℝ] E => A (z.2 : ℝ)) (he z.1).2.2.2.2
    rw [heR]
    exact h
  obtain ⟨F, hFix, hUnique, hNorm, hF⟩ :=
    CoarseLPFixedPointContinuity.exists_continuous_family
      (mStar := mStar) (μ := mStar / 2) (γ := γ) (C := C) dS hB hμ.le
      (by linarith only [hmStar]) hγ hC.le
      (fun β => (he β).2.1) (fun β => (he β).2.2.1)
      (fun β => (he β).2.2.2.1) (fun β i => hmass Yd β i) hm hR
  choose Z hZv hZtrace using fun (β : J) (u : S2) =>
    InterfaceCoarseRawCurve.exists_raw_curve_of_fixedPoint (β : P) S (dS β)
      (by rw [(he β).2.1]; exact hμ) (he β).1 (he β).2.2.2.2
      (hB β) u (F (β, u)) (hFix (β, u))
  have hZformula (β : J) (u : S2) (y : Ici S) :
      (Z β u).val y = basis (rates (β : P))
        (Real.exp (-(mStar / 2) * ((y : ℝ) - S)) • F (β, u) y) := by
    simpa only [(he β).2.1] using hZv β u y
  have hInverse (β : J) (u : S2) (W : rawRay (β : P) S) :
      Z β u = W ↔ stableTrace (β : P) S W = u := by
    constructor
    · intro h
      rw [← h]
      exact hZtrace β u
    · intro h
      apply (hbij (β : P) β.property S ((le_max_right YLP Yraw).trans hS)).1
      exact (hZtrace β u).trans h.symm
  have hZcont : Continuous (fun p : (J × S2) × Ici S =>
      (Z p.1.1 p.1.2).val p.2) := by
    have h := InterfaceCoarseRawCurve.continuous_physical_values
      (S := S) (μ := mStar / 2) (fun β : J => (β : P)) continuous_subtype_val F hF
    exact h.congr (fun p => (hZformula p.1.1 p.1.2 p.2).symm)
  refine ⟨mStar / 2, dS, F, Z, hμ, ?_, hB, hFix, hUnique, hNorm, hF,
    hZformula, hZtrace, hInverse, hZcont⟩
  intro β
  exact ⟨(he β).1, (he β).2.1, (he β).2.2.2.2⟩

/-- For an arbitrary parameter family in the ENTIRE raw class, continuity
of just its initial stable trace forces all four actual point values to be
jointly continuous in parameter and later ray time. The complete inverse
from the actual continuous LP producer is used to identify that same family. -/
theorem exists_uniform_raw_family_continuity
    (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ Ycont : ℝ, 1 ≤ Ycont ∧ ∀ S : ℝ, Ycont ≤ S →
      ∀ W : (β : J) → rawRay (β : P) S,
        Continuous (fun β : J => stableTrace (β : P) S (W β)) →
        Continuous (fun p : J × Ici S => (W p.1).val p.2) := by
  obtain ⟨Ycont, hYcont, hSource⟩ := exists_uniform_continuous_raw_inverse J hJ
  refine ⟨Ycont, hYcont, ?_⟩
  intro S hS W hW
  obtain ⟨μ, d, F, Z, _, _, _, _, _, _, _, _, _, hInv, hCont⟩ := hSource S hS
  have hIdentify (β : J) :
      Z β (stableTrace (β : P) S (W β)) = W β :=
    (hInv β (stableTrace (β : P) S (W β)) (W β)).mpr rfl
  have hInput : Continuous (fun p : J × Ici S =>
      ((p.1, stableTrace (p.1 : P) S (W p.1)), p.2)) :=
    (continuous_fst.prodMk (hW.comp continuous_fst)).prodMk continuous_snd
  exact (hCont.comp hInput).congr (fun p =>
    congrArg (fun V : rawRay (p.1 : P) S => V.val p.2) (hIdentify p.1))

/-- Initial actual Cauchy-value continuity gives stable-trace continuity
by the literal continuous inverse-coordinate matrix. No later continuity
of the raw family is assumed. -/
theorem continuous_initial_stableTrace
    (J : Set P) (S : ℝ) (W : (β : J) → rawRay (β : P) S)
    (hW : Continuous (fun β : J => (W β).val ⟨S, le_rfl⟩)) :
    Continuous (fun β : J => stableTrace (β : P) S (W β)) := by
  have hT : Continuous (fun β : J => inverseBasis (rates (β : P))) :=
    continuous_inverseBasis.comp (continuous_rates.comp continuous_subtype_val)
  have hV := hT.clm_apply hW
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun β : J => inverseBasis (rates (β : P))
      ((W β).val ⟨S, le_rfl⟩) 0)
    exact (continuous_apply 0).comp hV
  · change Continuous (fun β : J => inverseBasis (rates (β : P))
      ((W β).val ⟨S, le_rfl⟩) 1)
    exact (continuous_apply 1).comp hV

/-- The actual initial value is a sufficient input for the same unrestricted
raw-family consumer. This is designed for a fixed global H/G family whose
initial continuity is supplied at S, and whose later continuity then uses LP. -/
theorem exists_uniform_raw_family_continuity_of_initial_value
    (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ Ycont : ℝ, 1 ≤ Ycont ∧ ∀ S : ℝ, Ycont ≤ S →
      ∀ W : (β : J) → rawRay (β : P) S,
        Continuous (fun β : J => (W β).val ⟨S, le_rfl⟩) →
        Continuous (fun p : J × Ici S => (W p.1).val p.2) := by
  obtain ⟨Ycont, hYcont, hSource⟩ := exists_uniform_raw_family_continuity J hJ
  refine ⟨Ycont, hYcont, ?_⟩
  intro S hS W hW
  exact hSource S hS W (continuous_initial_stableTrace J S W hW)

end GiantVortex.InterfaceCoarseRawContinuity

end
