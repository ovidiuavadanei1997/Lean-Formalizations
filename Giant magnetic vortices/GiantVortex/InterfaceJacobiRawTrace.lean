module

public import GiantVortex.InterfaceJacobiRawRay
public import GiantVortex.InterfaceJacobiClosedRayDecay
public import GiantVortex.InterfaceCoarseData
public import GiantVortex.InterfaceJacobiCoordinateTransport
public import GiantVortex.CoarseLPBoundedVOC
import Mathlib.Tactic.FinCases

/-! Actual stable traces classify the entire value-only raw ray class at
all sufficiently late cutoffs. Raw bounds, bounded representatives and the
zero-weight integral identity are derived from the original raw membership.
No normalized mode, dimension or whole-global continuation is assumed. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.InterfaceJacobiRawTrace

open InterfaceJacobiRawRay InterfaceSpectralRates PositiveSpectralCoordinates
open InterfaceJacobiConjugation InterfaceJacobiCoordinateTransport

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "S2" => (Fin 2 → ℝ)

/-- The literal two stable spectral coordinates of the actual cutoff value.
It is defined on the entire raw module, with no choice of a solution. -/
@[expose] noncomputable def stableTrace (β : P) (Y : ℝ) :
    rawRay β Y →ₗ[ℝ] S2 where
  toFun Z :=
    ![inverseBasis (rates β) (Z.val ⟨Y, le_rfl⟩) 0,
      inverseBasis (rates β) (Z.val ⟨Y, le_rfl⟩) 1]
  map_add' Z W := by
    ext i
    fin_cases i
    · change inverseBasis (rates β) (Z.val ⟨Y, le_rfl⟩ + W.val ⟨Y, le_rfl⟩) 0 = _
      rw [map_add]
      rfl
    · change inverseBasis (rates β) (Z.val ⟨Y, le_rfl⟩ + W.val ⟨Y, le_rfl⟩) 1 = _
      rw [map_add]
      rfl
  map_smul' c Z := by
    ext i
    fin_cases i
    · change inverseBasis (rates β) (c • Z.val ⟨Y, le_rfl⟩) 0 = _
      rw [map_smul]
      rfl
    · change inverseBasis (rates β) (c • Z.val ⟨Y, le_rfl⟩) 1 = _
      rw [map_smul]
      rfl

theorem stableTrace_apply (β : P) (Y : ℝ) (Z : rawRay β Y) :
    stableTrace β Y Z =
      ![inverseBasis (rates β) (Z.val ⟨Y, le_rfl⟩) 0,
        inverseBasis (rates β) (Z.val ⟨Y, le_rfl⟩) 1] := rfl

private theorem spectral_field_apply (β : P) (A : E →L[ℝ] E) (z : E) :
    (diagonal β + A) z =
      (![ -mass β 0 * z 0, -mass β 1 * z 1,
           mass β 0 * z 2, mass β 1 * z 3] : E) + A z := by
  change diagonal β z + A z = _
  rw [diagonal_apply]

private theorem raw_bounded_representative
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (Y : ℝ) (Z : rawRay β Y) :
    ∃ F : Ici Y →ᵇ E, ∀ y : Ici Y, F y = Z.val y := by
  let f : ℝ → E := fun t => Z.val (projIci Y t)
  have hc : Continuous f := Z.val.continuous.comp
    ((continuous_const.max continuous_id).subtype_mk (fun t => le_max_left Y t))
  rcases (mem_rawRay_iff β Y Z.val).mp Z.property with ⟨hD, h0, h1⟩
  have hdf : ∀ y : ℝ, Y < y →
      HasDerivAt f (InterfaceJacobiMatrix.field β y (f y)) y := by
    intro y hy
    simpa only [f, projIci_of_mem (a := Y) (x := y) hy.le] using hD y hy
  obtain ⟨B, hB, hb⟩ :=
    InterfaceJacobiClosedRayDecay.state_bounded_on_Ici_of_value_limits
      J hJ β hβ Y f hc.continuousOn hdf h0 h1
  have hbZ (y : Ici Y) : ‖Z.val y‖ ≤ B := by
    have h := hb (y : ℝ) y.property
    simpa only [f, projIci_of_mem (a := Y) (x := (y : ℝ)) y.property] using h
  obtain ⟨F, hF, _⟩ := exists_BCF_of_bound Y Z.val B hB.le hbZ
  exact ⟨F, hF⟩

/-- Every raw state is compared to an actual weighted affine point only
after its bound and its literal unweighted VOC equation have been derived. -/
private theorem raw_eq_damped_point
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (Y : ℝ) (d : CoarseLP.Data Y)
    (hm : d.m = mass β) (hR : d.R = conjugatedRemainder β)
    (hB : CoarseLP.bound d ≤ (1 / 2 : ℝ)) (Z : rawRay β Y)
    (w : Ici Y →ᵇ E)
    (hw : w = CoarseLP.homogeneous d (stableTrace β Y Z) + CoarseLP.linearPart d w) :
    ∀ y : Ici Y, Z.val y = basis (rates β) (CoarseLP.damping d w y) := by
  obtain ⟨F, hF⟩ := raw_bounded_representative J hJ β hβ Y Z
  let V : Ici Y →ᵇ E := inverseBCF Y β F
  rcases (mem_rawRay_iff β Y Z.val).mp Z.property with ⟨hDZ, _, _⟩
  have hDF (y : ℝ) (hy : Y < y) :
      HasDerivAt (fun t : ℝ => F (projIci Y t))
        (InterfaceJacobiMatrix.field β y (F (projIci Y y))) y := by
    simpa only [hF, projIci_of_mem (a := Y) (x := y) hy.le] using hDZ y hy
  have hDV (y : ℝ) (hy : Y < y) :
      HasDerivAt (fun t : ℝ => V (projIci Y t))
        ((![ -(CoarseLP.zeroWeight d).m 0 * V ⟨y, hy.le⟩ 0,
              -(CoarseLP.zeroWeight d).m 1 * V ⟨y, hy.le⟩ 1,
               (CoarseLP.zeroWeight d).m 0 * V ⟨y, hy.le⟩ 2,
               (CoarseLP.zeroWeight d).m 1 * V ⟨y, hy.le⟩ 3] : E) +
          (CoarseLP.zeroWeight d).R y (V ⟨y, hy.le⟩)) y := by
    have h := (hasDerivAt_original_iff_conjugated β
      (fun t : ℝ => F (projIci Y t)) y).mp (hDF y hy)
    change HasDerivAt (fun t : ℝ => inverseBasis (rates β) (F (projIci Y t)))
      ((![ -d.m 0 * inverseBasis (rates β) (F ⟨y, hy.le⟩) 0,
            -d.m 1 * inverseBasis (rates β) (F ⟨y, hy.le⟩) 1,
             d.m 0 * inverseBasis (rates β) (F ⟨y, hy.le⟩) 2,
             d.m 1 * inverseBasis (rates β) (F ⟨y, hy.le⟩) 3] : E) +
        d.R y (inverseBasis (rates β) (F ⟨y, hy.le⟩))) y
    rw [hm, hR]
    rw [projIci_of_mem (a := Y) (x := y) hy.le] at h
    generalize hA : conjugatedRemainder β = A at h ⊢
    generalize hT : inverseBasis (rates β) = T at h ⊢
    have h' := h.congr_deriv (spectral_field_apply β (A y) (T (F ⟨y, hy.le⟩)))
    exact h'
  have hv := CoarseLP.fixedPoint_of_bounded_state_ode (CoarseLP.zeroWeight d) rfl V hDV
  have htrace :
      (![V ⟨Y, le_rfl⟩ 0, V ⟨Y, le_rfl⟩ 1] : S2) = stableTrace β Y Z := by
    rw [stableTrace_apply]
    simp only [V, inverseBCF_apply, hF]
  rw [htrace] at hv
  have hsame : V = CoarseLP.damping d w :=
    CoarseLP.eq_damped_fixedPoint d hB (stableTrace β Y Z) w V hw hv
  intro y
  calc
    Z.val y = F y := (hF y).symm
    _ = basis (rates β) (V y) := (basis_inverseBasis (rates β) (F y)).symm
    _ = basis (rates β) (CoarseLP.damping d w y) :=
      congrArg (fun H : Ici Y →ᵇ E => basis (rates β) (H y)) hsame

private theorem bijective_stableTrace_of_data
    (J : Set P) (hJ : IsCompact (closure J)) (β : P) (hβ : β ∈ J)
    (Y : ℝ) (d : CoarseLP.Data Y) (hμ : 0 < d.μ)
    (hm : d.m = mass β) (hR : d.R = conjugatedRemainder β)
    (hB : CoarseLP.bound d ≤ (1 / 2 : ℝ)) :
    Function.Bijective (stableTrace β Y) := by
  constructor
  · intro Z W htrace
    obtain ⟨w, hw, _⟩ := CoarseLP.existsUnique_fixedPoint d hB (stableTrace β Y Z)
    have hW : w = CoarseLP.homogeneous d (stableTrace β Y W) + CoarseLP.linearPart d w := by
      rw [← htrace]
      exact hw
    have hZeq := raw_eq_damped_point J hJ β hβ Y d hm hR hB Z w hw
    have hWeq := raw_eq_damped_point J hJ β hβ Y d hm hR hB W w hW
    apply Subtype.ext
    exact ContinuousMap.ext (fun y => (hZeq y).trans (hWeq y).symm)
  · intro u
    obtain ⟨w, hw, _⟩ := CoarseLP.existsUnique_fixedPoint d hB u
    let F : Ici Y →ᵇ E := basisBCF Y β (CoarseLP.damping d w)
    let Z : C(Ici Y, E) := ⟨F, F.continuous⟩
    have hD (y : ℝ) (hy : Y < y) :
        HasDerivAt (fun t : ℝ => Z (projIci Y t))
          (InterfaceJacobiMatrix.field β y (Z ⟨y, hy.le⟩)) y := by
      have hs := CoarseLP.damped_fixedPoint_hasDerivAt_on_Ioi d u w hw y hy
      have hInv :
          HasDerivAt (fun t : ℝ => inverseBasis (rates β) (F (projIci Y t)))
            ((diagonal β + conjugatedRemainder β y)
              (inverseBasis (rates β) (F (projIci Y y)))) y := by
        simpa only [F, basisBCF_apply, inverseBasis_basis, add_apply, diagonal_apply,
          hm, hR, projIci_of_mem (a := Y) (x := y) hy.le] using hs
      have hp := (hasDerivAt_original_iff_conjugated β
        (fun t : ℝ => F (projIci Y t)) y).mpr hInv
      change HasDerivAt (fun t : ℝ => F (projIci Y t))
        (InterfaceJacobiMatrix.field β y (F ⟨y, hy.le⟩)) y
      simpa only [projIci_of_mem (a := Y) (x := y) hy.le] using hp
    have hsLim := CoarseLP.damped_fixedPoint_tendsto_zero d hμ hB u w hw
    have hLim : Tendsto (fun t : ℝ => Z (projIci Y t)) atTop (𝓝 (0 : E)) := by
      have h := (basis (rates β)).continuous.continuousAt.tendsto.comp hsLim
      change Tendsto (fun t : ℝ => F (projIci Y t)) atTop (𝓝 (0 : E))
      simpa only [F, basisBCF_apply, Function.comp_def, map_zero] using h
    have h0 : Tendsto (fun t : ℝ => Z (projIci Y t) 0) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Pi.zero_apply] using
        (continuous_apply 0).continuousAt.tendsto.comp hLim
    have h1 : Tendsto (fun t : ℝ => Z (projIci Y t) 1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Pi.zero_apply] using
        (continuous_apply 1).continuousAt.tendsto.comp hLim
    let Zraw : rawRay β Y := ⟨Z, (mem_rawRay_iff β Y Z).mpr ⟨hD, h0, h1⟩⟩
    refine ⟨Zraw, ?_⟩
    rw [stableTrace_apply]
    change (![inverseBasis (rates β) (F ⟨Y, le_rfl⟩) 0,
      inverseBasis (rates β) (F ⟨Y, le_rfl⟩) 1] : S2) = u
    dsimp only [F]
    rw [basisBCF_apply, inverseBasis_basis, CoarseLP.damping_at_cutoff]
    have htrace := CoarseLP.stable_trace_of_fixedPoint d u w hw
    ext i
    fin_cases i
    · exact htrace.1
    · exact htrace.2

/-- Actual source data produce one cutoff before every parameter and later
ray. The classification ranges over the whole raw value-only carrier.
No coefficient bound, Data, contraction or normalized representation is an
outer premise. Numeric dimension and Cauchy-image reconstruction are later. -/
theorem exists_uniform_bijective_stableTrace (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ YLP : ℝ, 1 ≤ YLP ∧ ∀ β ∈ J, ∀ Y : ℝ, YLP ≤ Y →
      Function.Bijective (stableTrace β Y) := by
  obtain ⟨mStar, γ, C, YLP, hmStar, hμ, hγ, hC, hYLP, d, heq, hmass, hbound, hnorm⟩ :=
    InterfaceCoarseData.exists_uniform_source_data J hJ
  refine ⟨YLP, hYLP, ?_⟩
  intro β hβ Y hY
  let YI : Ici YLP := ⟨Y, hY⟩
  let βJ : J := ⟨β, hβ⟩
  have he := heq YI βJ
  have hb := hbound YI βJ
  have hμd : 0 < (d YI βJ).μ := by
    rw [he.2.1]
    exact hμ
  exact bijective_stableTrace_of_data J hJ β hβ Y (d YI βJ) hμd
    he.1 he.2.2.2.2 (hb.1.trans hb.2.1)

end GiantVortex.InterfaceJacobiRawTrace

end
