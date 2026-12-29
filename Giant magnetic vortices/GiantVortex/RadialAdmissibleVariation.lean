module

public import GiantVortex.RadialAdmissibleReplacement
public import GiantVortex.CompactPerturbationH1

/-! Actual compact variations of the full radial admissible class. Taking
absolute values permits signed tests even where a profile vanishes. -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace GiantVortex.RadialVariation

theorem abs_perturb_eqOn_outside {f ψ : ℝ → ℝ} {A B : ℝ} (t : ℝ)
    (hf : ∀ r : ℝ, 0 < r → 0 ≤ f r) (hs : tsupport ψ ⊆ Icc A B) :
    EqOn f (fun r => |f r + t * ψ r|) (Ioi 0 \ Icc A B) := by
  intro r hr
  have hz : ψ r = 0 := image_eq_zero_of_notMem_tsupport (fun h => hr.2 (hs h))
  simp only [hz, mul_zero, add_zero, abs_of_nonneg (hf r hr.1)]

theorem admissible_abs_perturb_on_interval {n : ℕ} {β A B : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} {ψ χ : ℝ → ℝ} (t : ℝ)
    (hU : RadialAdmissible n β U) (hA : 0 < A) (hAB : A ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Icc A B)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ Icc A B) :
    RadialAdmissible n β (fun r => |U.1 r + t * ψ r|, fun r => |U.2 r + t * χ r|) := by
  apply admissible_of_compact_replacement hU hA hAB
  · exact (hU.1.add (continuousOn_const.mul hψ.continuous.continuousOn)).abs
  · exact (hU.2.1.add (continuousOn_const.mul hχ.continuous.continuousOn)).abs
  · intro a b ha hab
    obtain ⟨hφAC, haAC, hφLp, hdφLp, haLp, hdaLp⟩ := hU.2.2.1 a b ha hab
    obtain ⟨hφAC', hφLp', hdφLp'⟩ := abs_perturb_local_h1 t hab hφAC hφLp hdφLp hψ hcψ
    obtain ⟨haAC', haLp', hdaLp'⟩ := abs_perturb_local_h1 t hab haAC haLp hdaLp hχ hcχ
    exact ⟨hφAC', haAC', hφLp', hdφLp', haLp', hdaLp'⟩
  · exact fun r _ => ⟨abs_nonneg _, abs_nonneg _⟩
  · exact abs_perturb_eqOn_outside t (fun r hr => (hU.2.2.2.1 r hr).1) hsψ
  · exact abs_perturb_eqOn_outside t (fun r hr => (hU.2.2.2.1 r hr).2) hsχ

end GiantVortex.RadialVariation
end
