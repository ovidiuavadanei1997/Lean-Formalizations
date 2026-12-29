module

public import GiantVortex.InterfaceJacobiRawTrace
public import GiantVortex.CoarseLPFixedPointContinuity
import Mathlib.Tactic.FinCases

/-! Literal physical curves from actual coarse affine points. The physical
curve lives only on its typed closed ray. Generic coefficient agreements are
explicit here and are discharged by the separate source-only producer. -/

public section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.InterfaceCoarseRawCurve

open InterfaceJacobiRawRay InterfaceJacobiRawTrace InterfaceSpectralRates
open PositiveSpectralCoordinates InterfaceJacobiConjugation
open InterfaceJacobiCoordinateTransport

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)
local notation "S2" => (Fin 2 → ℝ)

/-- An actual positively weighted affine point supplies a true member of
the entire value-only raw class, with its literal physical values and actual
stable trace. There is no equation or ordinary derivative before/at S. -/
theorem exists_raw_curve_of_fixedPoint
    (β : P) (S : ℝ) (d : CoarseLP.Data S) (hμ : 0 < d.μ)
    (hm : d.m = mass β) (hR : d.R = conjugatedRemainder β)
    (hB : CoarseLP.bound d ≤ (1 / 2 : ℝ)) (u : S2)
    (w : Ici S →ᵇ E)
    (hw : w = CoarseLP.homogeneous d u + CoarseLP.linearPart d w) :
    ∃ Z : rawRay β S,
      (∀ y : Ici S, Z.val y = basis (rates β)
        (Real.exp (-d.μ * ((y : ℝ) - S)) • w y)) ∧
      stableTrace β S Z = u := by
  let F : Ici S →ᵇ E := basisBCF S β (CoarseLP.damping d w)
  let Z : C(Ici S, E) := ⟨F, F.continuous⟩
  have hD (y : ℝ) (hy : S < y) :
      HasDerivAt (fun t : ℝ => Z (projIci S t))
        (InterfaceJacobiMatrix.field β y (Z ⟨y, hy.le⟩)) y := by
    have hs := CoarseLP.damped_fixedPoint_hasDerivAt_on_Ioi d u w hw y hy
    have hInv :
        HasDerivAt (fun t : ℝ => inverseBasis (rates β) (F (projIci S t)))
          ((diagonal β + conjugatedRemainder β y)
            (inverseBasis (rates β) (F (projIci S y)))) y := by
      simpa only [F, basisBCF_apply, inverseBasis_basis, add_apply, diagonal_apply,
        hm, hR, projIci_of_mem (a := S) (x := y) hy.le] using hs
    have hp := (hasDerivAt_original_iff_conjugated β
      (fun t : ℝ => F (projIci S t)) y).mpr hInv
    change HasDerivAt (fun t : ℝ => F (projIci S t))
      (InterfaceJacobiMatrix.field β y (F ⟨y, hy.le⟩)) y
    simpa only [projIci_of_mem (a := S) (x := y) hy.le] using hp
  have hsLim := CoarseLP.damped_fixedPoint_tendsto_zero d hμ hB u w hw
  have hLim : Tendsto (fun t : ℝ => Z (projIci S t)) atTop (𝓝 (0 : E)) := by
    have h := (basis (rates β)).continuous.continuousAt.tendsto.comp hsLim
    change Tendsto (fun t : ℝ => F (projIci S t)) atTop (𝓝 (0 : E))
    simpa only [F, basisBCF_apply, Function.comp_def, map_zero] using h
  have h0 : Tendsto (fun t : ℝ => Z (projIci S t) 0) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.zero_apply] using
      (continuous_apply 0).continuousAt.tendsto.comp hLim
  have h1 : Tendsto (fun t : ℝ => Z (projIci S t) 1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.zero_apply] using
      (continuous_apply 1).continuousAt.tendsto.comp hLim
  let Zraw : rawRay β S := ⟨Z, (mem_rawRay_iff β S Z).mpr ⟨hD, h0, h1⟩⟩
  refine ⟨Zraw, fun _ => rfl, ?_⟩
  rw [stableTrace_apply]
  change (![inverseBasis (rates β) (F ⟨S, le_rfl⟩) 0,
    inverseBasis (rates β) (F ⟨S, le_rfl⟩) 1] : S2) = u
  dsimp only [F]
  rw [basisBCF_apply, inverseBasis_basis, CoarseLP.damping_at_cutoff]
  have htrace := CoarseLP.stable_trace_of_fixedPoint d u w hw
  ext i
  fin_cases i
  · exact htrace.1
  · exact htrace.2

/-- Norm-continuous bounded functions have genuinely continuous joint
evaluation. Scalar damping and the actual parameter-dependent T preserve
this continuity on the same typed closed ray, including its cutoff. -/
theorem continuous_physical_values
    {A : Type*} [TopologicalSpace A] {S μ : ℝ}
    (b : A → P) (hb : Continuous b)
    (F : A × S2 → (Ici S →ᵇ E)) (hF : Continuous F) :
    Continuous (fun p : (A × S2) × Ici S =>
      basis (rates (b p.1.1))
        (Real.exp (-μ * ((p.2 : ℝ) - S)) • F p.1 p.2)) := by
  have hT : Continuous (fun p : (A × S2) × Ici S => basis (rates (b p.1.1))) :=
    (continuous_basis.comp (continuous_rates.comp hb)).comp
      (continuous_fst.comp continuous_fst)
  have hw : Continuous (fun p : (A × S2) × Ici S => F p.1 p.2) :=
    continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)
  have he : Continuous (fun p : (A × S2) × Ici S =>
      Real.exp (-μ * ((p.2 : ℝ) - S))) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  exact hT.clm_apply (he.smul hw)

end GiantVortex.InterfaceCoarseRawCurve

end
