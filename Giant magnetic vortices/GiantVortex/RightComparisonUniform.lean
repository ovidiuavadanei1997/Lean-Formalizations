module

public import GiantVortex.RightComparisonMaps
import GiantVortex.RightComparisonLinear
import GiantVortex.RightComparisonSmall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cutoff is chosen before the radius. The comparison constant may
depend on the cutoff, but works for all admissible couplings and radii. -/

public section
open Set
namespace GiantVortex.RightTail

theorem comparison_threshold (ρ M b : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M) (hb : 0 < b) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
      ∃ C : ℝ, 0 < C ∧ ∀ (β : Ioo (0 : ℝ) 4) (R : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ R → 8 ≤ Real.sqrt 2 * R → 8 ≤ Real.sqrt (2 * (β : ℝ)) * R →
      ∀ a : ℝ × ℝ, |a.1|+|a.2| ≤ M →
      ∀ U T : ℝ × ℝ → ExteriorC2Space β K,
        chartOn β K (some R) a b U → chartOn β K none a b T → compared R C U T := by
  obtain ⟨c,hc,hop⟩ := comparison_operators ρ hρ
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨K₀,hK₀,hs⟩ := comparison_cutoff hρ (show 0 ≤ b+20*c by positivity) hc'
  refine ⟨K₀,hK₀,?_⟩
  intro K hk
  have hK := hK₀.trans hk
  obtain ⟨A,hA,hlin⟩ := exists_linear_comparison ρ hρ K hK
  refine ⟨2*(3*A*(M+2+b+c)), by positivity, ?_⟩
  intro β R hg hR hm hμ a ha U T hu ht
  obtain ⟨L,V,hl,hv,ho⟩ := hop β K (some R) hK hg
    (fun t he => Option.some.inj he ▸ ⟨hR,hm⟩) (fun t he => Option.some.inj he ▸ ⟨hR,hμ⟩)
  obtain ⟨L',V',hl',hv',ho'⟩ := hop β K none hK hg
    (fun _ he => nomatch he) (fun _ he => nomatch he)
  obtain ⟨S,hS,hsmall,hwsmall⟩ := comparison_source hρ hc' hb hg hK hR (hs K hk)
  obtain ⟨hL,hV⟩ := hlin β R hg hR hm hμ
  have hw := wNorm_law (β:=β) hK hR
  have hRK := add_pos (zero_lt_one.trans_le hR) K.property
  have hr : residual L L' V V' (wNorm R) (3*A) (c*(R+(K:ℝ))) := by
    refine residual_of_bounds hRK.le hw (wNorm_le hK hR) ho ?_ ?_
    · intro z
      exact (wNorm_of_bound hK hR (hL L L' hl hl' z)).trans_eq (by ring)
    · intro f
      exact (wNorm_of_bound hK hR (hV f _ _ (hv f) (hv' f))).trans_eq (by ring)
  have he := absorb_comparison hb hc (mul_pos hc' hRK).le (by positivity) ha hw hsmall hwsmall
    ho ho' hr (chart_solves hb hS hl hv hu) (chart_solves hb hS hl' hv' ht)
  refine ⟨he,?_⟩
  intro z hz
  obtain ⟨h₀,h₁,h₂⟩ := he z hz
  exact trace_comparison hK hR hu.1 ht.1 hz h₀ h₁ h₂

end GiantVortex.RightTail
end
