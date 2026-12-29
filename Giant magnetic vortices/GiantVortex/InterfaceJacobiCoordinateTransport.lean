module

public import GiantVortex.InterfaceJacobiConjugation
public import GiantVortex.CoarseLPDamping
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linarith

/-! Actual constant-coordinate calculus and bounded-ray transport.
Physical coordinates are (xi,psi,xi prime,psi prime); spectral coordinates
are (stable0,stable1,unstable0,unstable1). No off-domain ODE is asserted. -/

public section

open Set
open scoped BoundedContinuousFunction

namespace GiantVortex.InterfaceJacobiCoordinateTransport

open InterfaceJacobiConjugation InterfaceSpectralRates PositiveSpectralCoordinates

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)

private theorem inverse_field_apply (β : P) (y : ℝ) (z : E) :
    inverseBasis (rates β) (InterfaceJacobiMatrix.field β y z) =
      (diagonal β + conjugatedRemainder β y) (inverseBasis (rates β) z) := by
  have h := congrArg (fun A : E →L[ℝ] E => A (inverseBasis (rates β) z))
    (conjugated_field_eq β y)
  change inverseBasis (rates β)
    (InterfaceJacobiMatrix.field β y (basis (rates β) (inverseBasis (rates β) z))) = _ at h
  simpa only [basis_inverseBasis] using h

private theorem field_basis_apply (β : P) (y : ℝ) (w : E) :
    InterfaceJacobiMatrix.field β y (basis (rates β) w) =
      basis (rates β) ((diagonal β + conjugatedRemainder β y) w) := by
  have h := congrArg (basis (rates β))
    (inverse_field_apply β y (basis (rates β) w))
  simpa only [basis_inverseBasis, inverseBasis_basis] using h

/-- Actual derivative equivalence on any supplied domain. No classical
regularity, boundedness or extra endpoint derivative is assumed. -/
theorem hasDerivWithinAt_original_iff_conjugated
    (β : P) (Z : ℝ → E) (S : Set ℝ) (y : ℝ) :
    HasDerivWithinAt Z (InterfaceJacobiMatrix.field β y (Z y)) S y ↔
      HasDerivWithinAt (fun t => inverseBasis (rates β) (Z t))
        ((diagonal β + conjugatedRemainder β y) (inverseBasis (rates β) (Z y))) S y := by
  constructor
  · intro hZ
    have h := (inverseBasis (rates β)).hasFDerivAt.comp_hasDerivWithinAt y hZ
    exact h.congr_deriv (inverse_field_apply β y (Z y))
  · intro hW
    have h := (basis (rates β)).hasFDerivAt.comp_hasDerivWithinAt y hW
    have hZ : HasDerivWithinAt Z
        (basis (rates β)
          ((diagonal β + conjugatedRemainder β y) (inverseBasis (rates β) (Z y)))) S y :=
      h.congr (fun t _ => (basis_inverseBasis (rates β) (Z t)).symm)
        (basis_inverseBasis (rates β) (Z y)).symm
    apply hZ.congr_deriv
    have hf := (field_basis_apply β y (inverseBasis (rates β) (Z y))).symm
    simpa only [basis_inverseBasis] using hf

/-- The same equivalence for genuine ordinary derivatives, at every actual
interior point where the supplied original equation is available. -/
theorem hasDerivAt_original_iff_conjugated
    (β : P) (Z : ℝ → E) (y : ℝ) :
    HasDerivAt Z (InterfaceJacobiMatrix.field β y (Z y)) y ↔
      HasDerivAt (fun t => inverseBasis (rates β) (Z t))
        ((diagonal β + conjugatedRemainder β y) (inverseBasis (rates β) (Z y))) y := by
  simpa only [hasDerivWithinAt_univ] using
    hasDerivWithinAt_original_iff_conjugated β Z univ y

/-- Continuous closed-ray states and their strict-interior equations are
transported exactly; no ordinary derivative at the cutoff is manufactured. -/
theorem closedRay_original_iff_conjugated (β : P) (Z : ℝ → E) (Y : ℝ) :
    (ContinuousOn Z (Ici Y) ∧ ∀ y : ℝ, Y < y →
      HasDerivAt Z (InterfaceJacobiMatrix.field β y (Z y)) y) ↔
    (ContinuousOn (fun t => inverseBasis (rates β) (Z t)) (Ici Y) ∧
      ∀ y : ℝ, Y < y → HasDerivAt (fun t => inverseBasis (rates β) (Z t))
        ((diagonal β + conjugatedRemainder β y) (inverseBasis (rates β) (Z y))) y) := by
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨(inverseBasis (rates β)).continuous.comp_continuousOn hc,
      fun y hy => (hasDerivAt_original_iff_conjugated β Z y).mp (hd y hy)⟩
  · rintro ⟨hc, hd⟩
    have hc' := (basis (rates β)).continuous.comp_continuousOn hc
    refine ⟨?_, fun y hy => (hasDerivAt_original_iff_conjugated β Z y).mpr (hd y hy)⟩
    simpa only [Function.comp_def, basis_inverseBasis] using hc'

/-- The literal constant physical-from-spectral map on the whole ray BCF
space, constructed by the existing continuous-linear postcomposition API. -/
@[expose] noncomputable def basisBCF (Y : ℝ) (β : P) :
    (Ici Y →ᵇ E) →L[ℝ] (Ici Y →ᵇ E) :=
  (basis (rates β)).compLeftContinuousBounded (Ici Y)

/-- The actual inverse-coordinate BCF map, without any growth or decay
assumption on an input beyond its genuine BCF carrier. -/
@[expose] noncomputable def inverseBCF (Y : ℝ) (β : P) :
    (Ici Y →ᵇ E) →L[ℝ] (Ici Y →ᵇ E) :=
  (inverseBasis (rates β)).compLeftContinuousBounded (Ici Y)

theorem basisBCF_apply (Y : ℝ) (β : P) (F : Ici Y →ᵇ E) (y : Ici Y) :
    basisBCF Y β F y = basis (rates β) (F y) := rfl

theorem inverseBCF_apply (Y : ℝ) (β : P) (F : Ici Y →ᵇ E) (y : Ici Y) :
    inverseBCF Y β F y = inverseBasis (rates β) (F y) := rfl

theorem inverse_basisBCF (Y : ℝ) (β : P) (F : Ici Y →ᵇ E) :
    inverseBCF Y β (basisBCF Y β F) = F := by
  apply BoundedContinuousFunction.ext
  intro y
  exact inverseBasis_basis (rates β) (F y)

theorem basis_inverseBCF (Y : ℝ) (β : P) (F : Ici Y →ᵇ E) :
    basisBCF Y β (inverseBCF Y β F) = F := by
  apply BoundedContinuousFunction.ext
  intro y
  exact basis_inverseBasis (rates β) (F y)

/-- An actual bounded-ray coordinate equivalence on the entire BCF carrier.
Its forward direction is spectral-to-physical; its inverse is physical-to-spectral. -/
@[expose] noncomputable def coordinatesBCF (Y : ℝ) (β : P) :
    (Ici Y →ᵇ E) ≃L[ℝ] (Ici Y →ᵇ E) :=
  ContinuousLinearEquiv.equivOfInverse (basisBCF Y β) (inverseBCF Y β)
    (inverse_basisBCF Y β) (basis_inverseBCF Y β)

theorem coordinatesBCF_apply (Y : ℝ) (β : P) (F : Ici Y →ᵇ E) :
    coordinatesBCF Y β F = basisBCF Y β F ∧
      (coordinatesBCF Y β).symm F = inverseBCF Y β F := ⟨rfl, rfl⟩

theorem norm_basisBCF_le (Y : ℝ) (β : P) : ‖basisBCF Y β‖ ≤ ‖basis (rates β)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro F
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg F))).mpr
  intro y
  calc
    ‖basisBCF Y β F y‖ ≤ ‖basis (rates β)‖ * ‖F y‖ := (basis (rates β)).le_opNorm _
    _ ≤ ‖basis (rates β)‖ * ‖F‖ :=
      mul_le_mul_of_nonneg_left (F.norm_coe_le_norm y) (norm_nonneg _)

theorem norm_inverseBCF_le (Y : ℝ) (β : P) :
    ‖inverseBCF Y β‖ ≤ ‖inverseBasis (rates β)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro F
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg F))).mpr
  intro y
  calc
    ‖inverseBCF Y β F y‖ ≤ ‖inverseBasis (rates β)‖ * ‖F y‖ := (inverseBasis (rates β)).le_opNorm _
    _ ≤ ‖inverseBasis (rates β)‖ * ‖F‖ :=
      mul_le_mul_of_nonneg_left (F.norm_coe_le_norm y) (norm_nonneg _)

/-- Compactness produces a common coordinate norm bound before every
parameter and every real cutoff, including empty parameter sets. -/
theorem exists_uniform_BCF_coordinate_bound (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ K : ℝ, 0 < K ∧ ∀ β ∈ J, ∀ Y : ℝ,
      ‖basisBCF Y β‖ + ‖inverseBCF Y β‖ ≤ K := by
  have hS : IsCompact (rates '' closure J) := hJ.image continuous_rates
  obtain ⟨K, hK, hb⟩ := exists_uniform_matrix_bound (rates '' closure J) hS
  refine ⟨K, hK, ?_⟩
  intro β hβ Y
  have h := hb (rates β) (mem_image_of_mem rates (subset_closure hβ))
  exact (add_le_add (norm_basisBCF_le Y β) (norm_inverseBCF_le Y β)).trans h

/-- A genuine bounded representative is constructed only after its actual
continuous ray and bound are supplied; no bound is part of a raw ODE class. -/
theorem exists_BCF_of_bound (Y : ℝ) (Z : C(Ici Y, E)) (B : ℝ)
    (hB : 0 ≤ B) (hbound : ∀ y : Ici Y, ‖Z y‖ ≤ B) :
    ∃ F : Ici Y →ᵇ E, (∀ y : Ici Y, F y = Z y) ∧ ‖F‖ ≤ B := by
  let F : Ici Y →ᵇ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup Z Z.continuous B hbound
  exact ⟨F, fun _ => rfl,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le Z.continuous hB hbound⟩

/-- The same actual bounded restriction for ambient curves; values outside
Ici Y are never used by the constructor or asserted to solve any equation. -/
theorem exists_BCF_of_continuousOn_bound (Y : ℝ) (Z : ℝ → E)
    (hc : ContinuousOn Z (Ici Y)) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ y : ℝ, Y ≤ y → ‖Z y‖ ≤ B) :
    ∃ F : Ici Y →ᵇ E, (∀ y : Ici Y, F y = Z (y : ℝ)) ∧ ‖F‖ ≤ B := by
  exact exists_BCF_of_bound Y ⟨fun y => Z (y : ℝ), hc.domRestrict⟩ B hB
    (fun y => hbound (y : ℝ) y.property)

/-- Constant coordinates commute with the existing one-way damping map.
No inverse growing-weight map on arbitrary bounded functions is asserted. -/
theorem BCF_coordinates_damping {Y : ℝ} (β : P) (d : CoarseLP.Data Y)
    (F : Ici Y →ᵇ E) :
    basisBCF Y β (CoarseLP.damping d F) = CoarseLP.damping d (basisBCF Y β F) ∧
      inverseBCF Y β (CoarseLP.damping d F) = CoarseLP.damping d (inverseBCF Y β F) := by
  constructor
  · apply BoundedContinuousFunction.ext
    intro y
    change basis (rates β) (Real.exp (-d.μ * ((y : ℝ) - Y)) • F y) =
      Real.exp (-d.μ * ((y : ℝ) - Y)) • basis (rates β) (F y)
    exact (basis (rates β)).map_smul _ _
  · apply BoundedContinuousFunction.ext
    intro y
    change inverseBasis (rates β) (Real.exp (-d.μ * ((y : ℝ) - Y)) • F y) =
      Real.exp (-d.μ * ((y : ℝ) - Y)) • inverseBasis (rates β) (F y)
    exact (inverseBasis (rates β)).map_smul _ _

end GiantVortex.InterfaceJacobiCoordinateTransport

end
