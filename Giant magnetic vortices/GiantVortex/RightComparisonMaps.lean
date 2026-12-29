module

public import GiantVortex.RightComparisonOperators
public import GiantVortex.RightComparisonNormTrace
import GiantVortex.RightComparisonSource
import GiantVortex.RightComparisonCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single nonlinear source and two estimates on the larger ball used
for the variations. The fixed points themselves stay in the original ball. -/

noncomputable section
public section
open Set
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {ρ R b c : ℝ}

theorem comparison_source (hρ : 0 < ρ) (hc : 0 < c) (hb : 0 < b)
    (hg : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (hsmall : let B := b+20*c
              c * ((34*B + 21*B^2) * ((1+1/ρ) * Real.exp (-(2*ρ)*(K:ℝ)))) ≤ 1/32 ∧
              c * ((34*B + 21*B^2) * Real.exp (-(3*ρ)*(K:ℝ))) ≤ 1/32) :
    ∃ S : ExteriorC2Space β K → Forcing K,
      scaled ρ S ∧ smallSource S b c ∧ weightedSmall S (wNorm R) b c (c*(R+(K:ℝ))) := by
  obtain ⟨S,hS,hzero,hs,hLip⟩ := exists_sources β K hρ hg
  have hB : 0 ≤ b+20*c := by linarith
  have h₂ := scaled_d2 hS hs
  refine ⟨S,hs,⟨hS,hzero,h₂,?_⟩,scaled_d1 hS hs,h₂,
    source_weighted hρ hB hc hg hK hR hsmall.1 hs⟩
  intro u v hu hv
  refine (mul_le_mul_of_nonneg_left (hLip _ hB u v hu hv) hc.le).trans ?_
  have hi := mul_le_mul_of_nonneg_right hsmall.2 (norm_nonneg (u-v))
  linarith only [hi]

@[expose] def chartOn (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) (r : Option ℝ)
    (a : ℝ × ℝ) (b : ℝ) (U : ℝ × ℝ → ExteriorC2Space β K) : Prop :=
  ContDiffOn ℝ 2 U disk ∧ ContDiffOn ℝ 2 (fun z => cauchyTrace (U z)) disk ∧
  ∀ z ∈ disk, ‖U z‖ ≤ b/2 ∧ volterra r (a+z) (U z) (U z) ∧
    ∀ v, ‖v‖ ≤ b → volterra r (a+z) v v → v = U z

theorem exists_chart {r : Option ℝ} {a : ℝ × ℝ} {κ : ℝ} (h : family β K r a b κ) :
    ∃ U, chartOn β K r a b U :=
  family_solutions h

theorem chart_solves {r : Option ℝ} {a : ℝ × ℝ} {U : ℝ × ℝ → ExteriorC2Space β K}
    {S : ExteriorC2Space β K → Forcing K} {L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K}
    {V : Forcing K →L[ℝ] ExteriorC2Space β K}
    (hb : 0 < b) (hs : scaled ρ S) (hl : basis r L) (hv : ∀ f, acts r ρ f (V f))
    (hu : chartOn β K r a b U) : solves S L V a b U :=
  solve_from_volterra hs hl hv hu.1 fun z hz =>
    ⟨(hu.2.2 z hz).1.trans (half_le_self hb.le), (hu.2.2 z hz).2.1⟩

@[expose] def compared (R C : ℝ) (U V : ℝ × ℝ → ExteriorC2Space β K) : Prop :=
  closeJets (wNorm R) C U V ∧ ∀ z ∈ disk,
    let T := fun x => cauchyTrace (U x) - cauchyTrace (V x)
    C / (R + (K : ℝ)) ≤ C / R ∧ ‖T z‖ ≤ C / (R + (K : ℝ)) ∧
      (∀ h, ‖h‖ ≤ 1 → ‖d1 T z h‖ ≤ C / (R + (K : ℝ))) ∧
      (∀ h k, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → ‖d2 T z h k‖ ≤ C / (R + (K : ℝ)))

end GiantVortex.RightTail
end
