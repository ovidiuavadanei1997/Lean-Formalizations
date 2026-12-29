module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive gauge-square coordinates on their actual source carrier

The public inverse and reduced profile are defined only for a valid positive
classical gauge and a positive coordinate. Their meaning is fixed by the
proved coordinate bijection and its actual Equiv inverse. The private real
backends have explicit off-domain values solely for local real calculus.
Their exact positive restrictions are proved before calculus is transferred
to any real auxiliary realization agreeing with the typed public objects.
No source meaning or equation is asserted outside the positive half-line.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.CHMOReducedCoordinates

/-- A literal positive classical gauge profile with the actual endpoint data.
Bijection and inverse regularity are consequences, not fields of this data. -/
structure PositiveGauge where
  profile : ℝ → ℝ
  regular : ContDiff ℝ 2 profile
  positive : ∀ X, 0 < profile X
  derivative_positive : ∀ X, 0 < deriv profile X
  left_limit : Tendsto profile atBot (𝓝 0)
  right_limit : Tendsto profile atTop atTop

/-- The literal new independent coordinate. -/
private def squareReal (A : ℝ → ℝ) (X : ℝ) : ℝ := A X ^ 2

/-- The same coordinate map with its actual positive target carrier. -/
private def positiveSquareReal (A : ℝ → ℝ) (hApos : ∀ X, 0 < A X) (X : ℝ) : Ioi (0 : ℝ) :=
  ⟨squareReal A X, sq_pos_of_pos (hApos X)⟩

/-- The selected inverse on positive coordinates, with explicit value zero
elsewhere. Correctness on the positive carrier is proved below. -/
private noncomputable def inverseReal (A : ℝ → ℝ) (R : ℝ) : ℝ :=
  if 0 < R then Function.invFun (squareReal A) R else 0

/-- The literal reduced gauge profile. All calculus assertions are restricted
to the positive half-line. -/
private noncomputable def reducedReal (A : ℝ → ℝ) (R : ℝ) : ℝ :=
  deriv A (inverseReal A R) ^ 2

private theorem hasDerivAt_squareReal (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (X : ℝ) :
    HasDerivAt (squareReal A) (2 * A X * deriv A X) X := by
  have h := ((hA.differentiable (by norm_num) X).hasDerivAt).pow 2
  have heq : A ^ 2 = squareReal A := by funext x; rfl
  rw [heq] at h
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h

/-- Strict monotonicity follows from the actual positive derivative 2AA′. -/
private theorem squareReal_strictMono (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X) : StrictMono (squareReal A) := by
  apply strictMono_of_deriv_pos
  intro X
  rw [(hasDerivAt_squareReal A hA X).deriv]
  exact mul_pos (mul_pos (by norm_num) (hApos X)) (hAprime X)

/-- The two actual endpoint limits and continuity give every positive
coordinate a preimage. No inverse or inverse continuity is assumed. -/
private theorem squareReal_surjOn_positive (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop) :
    SurjOn (squareReal A) univ (Ioi (0 : ℝ)) := by
  intro R hR
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  obtain ⟨a, ha⟩ := (hleft.eventually (eventually_lt_nhds hs)).exists
  obtain ⟨b, hb⟩ := (hright.eventually_ge_atTop (Real.sqrt R)).exists
  obtain ⟨X, hX⟩ := mem_range_of_exists_le_of_exists_ge hA.continuous ⟨a, ha.le⟩ ⟨b, hb⟩
  refine ⟨X, mem_univ X, ?_⟩
  change A X ^ 2 = R
  rw [hX, Real.sq_sqrt hR.le]

/-- The actual coordinate map is a bijection onto the positive carrier. -/
private theorem positiveSquareReal_bijective (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop) :
    Function.Bijective (positiveSquareReal A hApos) := by
  refine ⟨?_, ?_⟩
  · intro X Y h
    exact (squareReal_strictMono A hA hApos hAprime).injective (congrArg Subtype.val h)
  · intro R
    obtain ⟨X, _, hX⟩ := squareReal_surjOn_positive A hA hleft hright R.property
    exact ⟨X, Subtype.ext hX⟩

/-- The selected inverse recovers every original point. -/
private theorem inverseReal_squareReal (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X) (X : ℝ) :
    inverseReal A (squareReal A X) = X := by
  have hpos : 0 < squareReal A X := sq_pos_of_pos (hApos X)
  rw [inverseReal, ite_eq_left hpos]
  exact Function.leftInverse_invFun (squareReal_strictMono A hA hApos hAprime).injective X

/-- Every positive coordinate is recovered by the actual map after inversion. -/
private theorem squareReal_inverseReal (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop)
    (R : ℝ) (hR : 0 < R) : squareReal A (inverseReal A R) = R := by
  obtain ⟨X, _, hX⟩ := squareReal_surjOn_positive A hA hleft hright hR
  rw [inverseReal, ite_eq_left hR]
  exact Function.invFun_eq ⟨X, hX⟩

/-- The derivative of the actual inverse is obtained from the strict inverse
function theorem and the proved inverse identities. -/
private theorem hasDerivAt_inverseReal (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop)
    (R : ℝ) (hR : 0 < R) :
    HasDerivAt (inverseReal A)
      (1 / (2 * A (inverseReal A R) * deriv A (inverseReal A R))) R := by
  let X := inverseReal A R
  have hpos : 0 < 2 * A X * deriv A X :=
    mul_pos (mul_pos (by norm_num) (hApos X)) (hAprime X)
  have hsq : ContDiff ℝ 2 (squareReal A) := hA.pow 2
  have hstrict := hsq.contDiffAt.hasStrictDerivAt' (hasDerivAt_squareReal A hA X)
    (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hlocal : ∀ᶠ Y in 𝓝 X, inverseReal A (squareReal A Y) = Y :=
    Eventually.of_forall (inverseReal_squareReal A hA hApos hAprime)
  have hinv := hstrict.to_local_left_inverse (ne_of_gt hpos) hlocal
  have hXR : squareReal A X = R := squareReal_inverseReal A hA hleft hright R hR
  rw [hXR] at hinv
  simpa only [one_div] using hinv.hasDerivAt

/-- The actual inverse is C¹ on the positive half-line. -/
private theorem contDiffOn_one_inverseReal (A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop) :
    ContDiffOn ℝ 1 (inverseReal A) (Ioi (0 : ℝ)) := by
  have hd : DifferentiableOn ℝ (inverseReal A) (Ioi (0 : ℝ)) :=
    fun R hR => (hasDerivAt_inverseReal A hA hApos hAprime hleft hright R hR).differentiableAt.differentiableWithinAt
  have hden : ContinuousOn
      (fun R => 2 * A (inverseReal A R) * deriv A (inverseReal A R)) (Ioi (0 : ℝ)) :=
    (continuousOn_const.mul (hA.continuous.comp_continuousOn hd.continuousOn)).mul
      ((hA.continuous_deriv (by norm_num)).comp_continuousOn hd.continuousOn)
  have hform : ContinuousOn
      (fun R => 1 / (2 * A (inverseReal A R) * deriv A (inverseReal A R))) (Ioi (0 : ℝ)) :=
    continuousOn_const.div hden (fun R _ => ne_of_gt
      (mul_pos (mul_pos (by norm_num) (hApos _)) (hAprime _)))
  have hdc : ContinuousOn (deriv (inverseReal A)) (Ioi (0 : ℝ)) :=
    hform.congr (fun R hR => (hasDerivAt_inverseReal A hA hApos hAprime hleft hright R hR).deriv)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hd, by norm_num, contDiffOn_zero.mpr hdc⟩

/-- The actual reduced gauge has first derivative Ψ² at the inverse point. -/
private theorem hasDerivAt_reducedReal (Ψ A : ℝ → ℝ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop)
    (hode : ∀ X, deriv (deriv A) X = Ψ X ^ 2 * A X) (R : ℝ) (hR : 0 < R) :
    HasDerivAt (reducedReal A) (Ψ (inverseReal A R) ^ 2) R := by
  let X := inverseReal A R
  have hinv := hasDerivAt_inverseReal A hA hApos hAprime hleft hright R hR
  have h := (((hA.differentiable_deriv_two X).hasDerivAt).comp R hinv).pow 2
  have heq : ((deriv A) ∘ inverseReal A) ^ 2 = reducedReal A := by funext x; rfl
  rw [heq] at h
  have hcoeff : (2 : ℝ) * deriv A X *
      (deriv (deriv A) X * (1 / (2 * A X * deriv A X))) = Ψ X ^ 2 := by
    rw [hode]
    field_simp [ne_of_gt (hApos X), ne_of_gt (hAprime X)]
  dsimp only [X] at h hcoeff
  simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, hcoeff] using h

/-- The second actual reduced derivative uses only C² original profiles. -/
private theorem hasDerivAt_reducedReal_deriv (Ψ A : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop)
    (hode : ∀ X, deriv (deriv A) X = Ψ X ^ 2 * A X) (R : ℝ) (hR : 0 < R) :
    HasDerivAt (deriv (reducedReal A))
      (Ψ (inverseReal A R) * deriv Ψ (inverseReal A R) /
        (A (inverseReal A R) * deriv A (inverseReal A R))) R := by
  let X := inverseReal A R
  have hinv := hasDerivAt_inverseReal A hA hApos hAprime hleft hright R hR
  have h := ((((hΨ.differentiable (by norm_num) X).hasDerivAt).comp R hinv).pow 2)
  have heq : (Ψ ∘ inverseReal A) ^ 2 = (fun S => Ψ (inverseReal A S) ^ 2) := by
    funext S
    rfl
  rw [heq] at h
  have hcoeff : (2 : ℝ) * Ψ X *
      (deriv Ψ X * (1 / (2 * A X * deriv A X))) = Ψ X * deriv Ψ X / (A X * deriv A X) := by
    ring
  have hprofile : HasDerivAt (fun S => Ψ (inverseReal A S) ^ 2)
      (Ψ X * deriv Ψ X / (A X * deriv A X)) R := by
    dsimp only [X] at h hcoeff ⊢
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, hcoeff] using h
  apply hprofile.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hR] with S hS
  exact (hasDerivAt_reducedReal Ψ A hA hApos hAprime hleft hright hode S hS).deriv

/-- The literal reduced profile is C² on its genuine positive-coordinate
domain. No regularity or equation is asserted at nonpositive coordinates. -/
private theorem contDiffOn_two_reducedReal (Ψ A : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ) (hA : ContDiff ℝ 2 A)
    (hApos : ∀ X, 0 < A X) (hAprime : ∀ X, 0 < deriv A X)
    (hleft : Tendsto A atBot (𝓝 0)) (hright : Tendsto A atTop atTop)
    (hode : ∀ X, deriv (deriv A) X = Ψ X ^ 2 * A X) :
    ContDiffOn ℝ 2 (reducedReal A) (Ioi (0 : ℝ)) := by
  have hd : DifferentiableOn ℝ (reducedReal A) (Ioi (0 : ℝ)) :=
    fun R hR => (hasDerivAt_reducedReal Ψ A hA hApos hAprime hleft hright hode R hR).differentiableAt.differentiableWithinAt
  have hI := contDiffOn_one_inverseReal A hA hApos hAprime hleft hright
  have hΨone : ContDiff ℝ 1 Ψ := hΨ.of_le (by norm_num)
  have hfirst : ContDiffOn ℝ 1 (fun R => Ψ (inverseReal A R) ^ 2) (Ioi (0 : ℝ)) :=
    (hΨone.fun_comp_contDiffOn hI).pow 2
  have hderiv : ContDiffOn ℝ 1 (deriv (reducedReal A)) (Ioi (0 : ℝ)) :=
    hfirst.congr (fun R hR => (hasDerivAt_reducedReal Ψ A hA hApos hAprime hleft hright hode R hR).deriv)
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hd, by norm_num, hderiv⟩

/-- The actual source coordinate, with positive target and a valid gauge. -/
@[expose] def coordinateMap (d : PositiveGauge) (X : ℝ) : Ioi (0 : ℝ) :=
  ⟨d.profile X ^ 2, sq_pos_of_pos (d.positive X)⟩

theorem coordinateMap_strictMono (d : PositiveGauge) : StrictMono (coordinateMap d) := by
  intro X Y hXY
  exact squareReal_strictMono d.profile d.regular d.positive d.derivative_positive hXY

/-- Bijection is derived from the six literal gauge data fields. -/
theorem coordinateMap_bijective (d : PositiveGauge) : Function.Bijective (coordinateMap d) :=
  positiveSquareReal_bijective d.profile d.regular d.positive d.derivative_positive
    d.left_limit d.right_limit

/-- The actual coordinate equivalence, built only after bijection is proved. -/
@[expose] noncomputable def coordinateEquiv (d : PositiveGauge) : ℝ ≃ Ioi (0 : ℝ) :=
  Equiv.ofBijective (coordinateMap d) (coordinateMap_bijective d)

/-- The actual inverse on its entire positive source carrier. -/
@[expose] noncomputable def coordinateInverse (d : PositiveGauge) (R : Ioi (0 : ℝ)) : ℝ :=
  (coordinateEquiv d).symm R

theorem coordinateMap_inverse (d : PositiveGauge) (R : Ioi (0 : ℝ)) :
    coordinateMap d (coordinateInverse d R) = R :=
  (coordinateEquiv d).apply_symm_apply R

theorem coordinateInverse_map (d : PositiveGauge) (X : ℝ) :
    coordinateInverse d (coordinateMap d X) = X :=
  (coordinateEquiv d).symm_apply_apply X

/-- Complete characterization on the whole typed carrier: the inverse is
exactly the unique original point with the prescribed positive gauge square. -/
theorem coordinateInverse_eq_iff (d : PositiveGauge) (R : Ioi (0 : ℝ)) (X : ℝ) :
    coordinateInverse d R = X ↔ d.profile X ^ 2 = (R : ℝ) := by
  constructor
  · intro hX
    have h := congrArg Subtype.val (coordinateMap_inverse d R)
    rw [hX] at h
    exact h
  · intro hX
    have hmap : coordinateMap d X = R := Subtype.ext hX
    rw [← hmap]
    exact coordinateInverse_map d X

theorem coordinate_unique_preimage (d : PositiveGauge) (R : Ioi (0 : ℝ)) :
    ∃! X : ℝ, d.profile X ^ 2 = (R : ℝ) := by
  refine ⟨coordinateInverse d R, (coordinateInverse_eq_iff d R _).mp rfl, ?_⟩
  intro X hX
  exact ((coordinateInverse_eq_iff d R X).mpr hX).symm

/-- The actual reduced profile, meaningful at every point of its entire
public carrier of valid gauges and positive coordinates. -/
@[expose] noncomputable def reducedGauge (d : PositiveGauge) (R : Ioi (0 : ℝ)) : ℝ :=
  deriv d.profile (coordinateInverse d R) ^ 2

private theorem inverseReal_eq_coordinateInverse (d : PositiveGauge) (R : ℝ) (hR : 0 < R) :
    inverseReal d.profile R = coordinateInverse d ⟨R, hR⟩ := by
  have hmap : d.profile (inverseReal d.profile R) ^ 2 = R :=
    squareReal_inverseReal d.profile d.regular d.left_limit d.right_limit R hR
  exact ((coordinateInverse_eq_iff d ⟨R, hR⟩ _).mpr hmap).symm

private theorem reducedReal_eq_reducedGauge (d : PositiveGauge) (R : ℝ) (hR : 0 < R) :
    reducedReal d.profile R = reducedGauge d ⟨R, hR⟩ := by
  unfold reducedReal reducedGauge
  rw [inverseReal_eq_coordinateInverse d R hR]

/-- Every real auxiliary realization of the typed inverse has the actual
inverse derivative at every positive coordinate. No regularity of that
realization is an input. -/
theorem hasDerivAt_inverse_realization (d : PositiveGauge) (v : ℝ → ℝ)
    (hv : ∀ R (hR : 0 < R), v R = coordinateInverse d ⟨R, hR⟩)
    (R : ℝ) (hR : 0 < R) :
    HasDerivAt v
      (1 / (2 * d.profile (coordinateInverse d ⟨R, hR⟩) *
        deriv d.profile (coordinateInverse d ⟨R, hR⟩))) R := by
  have h := hasDerivAt_inverseReal d.profile d.regular d.positive d.derivative_positive
    d.left_limit d.right_limit R hR
  rw [inverseReal_eq_coordinateInverse d R hR] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hR] with S hS
  exact (hv S hS).trans (inverseReal_eq_coordinateInverse d S hS).symm

/-- Any real realization agreeing exactly with the typed inverse is C¹ on
the genuine open positive domain; its values elsewhere are unconstrained. -/
theorem contDiffOn_one_inverse_realization (d : PositiveGauge) (v : ℝ → ℝ)
    (hv : ∀ R (hR : 0 < R), v R = coordinateInverse d ⟨R, hR⟩) :
    ContDiffOn ℝ 1 v (Ioi (0 : ℝ)) := by
  apply (contDiffOn_one_inverseReal d.profile d.regular d.positive d.derivative_positive
    d.left_limit d.right_limit).congr
  intro R hR
  exact (hv R hR).trans (inverseReal_eq_coordinateInverse d R hR).symm

/-- The first derivative of any real realization of the actual reduced
profile follows from the actual gauge ODE. -/
theorem hasDerivAt_reduced_realization (d : PositiveGauge) (Ψ : ℝ → ℝ)
    (hode : ∀ X, deriv (deriv d.profile) X = Ψ X ^ 2 * d.profile X)
    (u : ℝ → ℝ) (hu : ∀ R (hR : 0 < R), u R = reducedGauge d ⟨R, hR⟩)
    (R : ℝ) (hR : 0 < R) :
    HasDerivAt u (Ψ (coordinateInverse d ⟨R, hR⟩) ^ 2) R := by
  have h := hasDerivAt_reducedReal Ψ d.profile d.regular d.positive d.derivative_positive
    d.left_limit d.right_limit hode R hR
  rw [inverseReal_eq_coordinateInverse d R hR] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hR] with S hS
  exact (hu S hS).trans (reducedReal_eq_reducedGauge d S hS).symm

/-- The second actual reduced derivative transfers to every exact positive
realization, using only C² original profiles. -/
theorem hasDerivAt_deriv_reduced_realization (d : PositiveGauge) (Ψ : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ)
    (hode : ∀ X, deriv (deriv d.profile) X = Ψ X ^ 2 * d.profile X)
    (u : ℝ → ℝ) (hu : ∀ R (hR : 0 < R), u R = reducedGauge d ⟨R, hR⟩)
    (R : ℝ) (hR : 0 < R) :
    HasDerivAt (deriv u)
      (Ψ (coordinateInverse d ⟨R, hR⟩) * deriv Ψ (coordinateInverse d ⟨R, hR⟩) /
        (d.profile (coordinateInverse d ⟨R, hR⟩) *
          deriv d.profile (coordinateInverse d ⟨R, hR⟩))) R := by
  have h := hasDerivAt_reducedReal_deriv Ψ d.profile hΨ d.regular d.positive
    d.derivative_positive d.left_limit d.right_limit hode R hR
  rw [inverseReal_eq_coordinateInverse d R hR] at h
  have heq : u =ᶠ[𝓝 R] reducedReal d.profile := by
    filter_upwards [eventually_gt_nhds hR] with S hS
    exact (hu S hS).trans (reducedReal_eq_reducedGauge d S hS).symm
  exact h.congr_of_eventuallyEq heq.deriv

/-- Every real auxiliary realization of the typed source profile is C² on
the positive half-line. Agreement is its only additional defining condition. -/
theorem contDiffOn_two_reduced_realization (d : PositiveGauge) (Ψ : ℝ → ℝ)
    (hΨ : ContDiff ℝ 2 Ψ)
    (hode : ∀ X, deriv (deriv d.profile) X = Ψ X ^ 2 * d.profile X)
    (u : ℝ → ℝ) (hu : ∀ R (hR : 0 < R), u R = reducedGauge d ⟨R, hR⟩) :
    ContDiffOn ℝ 2 u (Ioi (0 : ℝ)) := by
  apply (contDiffOn_two_reducedReal Ψ d.profile hΨ d.regular d.positive d.derivative_positive
    d.left_limit d.right_limit hode).congr
  intro R hR
  exact (hu R hR).trans (reducedReal_eq_reducedGauge d R hR).symm

end GiantVortex.CHMOReducedCoordinates

end
