module

public import GiantVortex.RightTailUniformBall
public import GiantVortex.ExteriorBesselParameterDomain
import GiantVortex.SaturatingBesselParameters
import Mathlib.Tactic.Linarith

/-! Compact coupling sets and the actual magnetic radius. The rate chosen
on each nonempty compact set is exactly one eighth of the infimum. -/

noncomputable section
public section
open Set
namespace GiantVortex.RightTail
open RadialExterior
open scoped Classical

@[expose] def margin (J : Set (Ioo (0 : ℝ) 4)) : ℝ :=
  if J.Nonempty then
    sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))) / 8
  else 1

theorem margin_spec (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    0 < margin J ∧ ∀ β ∈ J,
      4 * margin J < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) := by
  by_cases hn : J.Nonempty
  · obtain ⟨ρ, hρ, hg⟩ := exists_exterior_bessel_spectral_gap J hJ hn
    rw [margin, ite_eq_left hn]
    exact ⟨by linarith only [hρ,hg],
      exterior_bessel_gap_pointwise J (by linarith only [hρ,hg])⟩
  · exact ⟨by rw [margin, ite_eq_right hn]; exact zero_lt_one, fun β hβ => (hn ⟨β,hβ⟩).elim⟩

/-- All sufficiently late cutoffs use one ball and one contraction factor
for both problems. The same degree threshold covers every full minimizer. -/
theorem compact_families (G H : Ioo (0 : ℝ) 4 → ℝ) (hG : Continuous G) (hH : Continuous H)
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (D : ℝ) :
    ∃ b : ℝ, 0 < b ∧ D < b ∧ ∃ A : ℝ, 0 < A ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
    ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
      let κ := A * Real.exp (-(3 * margin J) * (K : ℝ))
      κ ≤ 1/3 ∧ ∀ β ∈ J,
        family β K none (G β,H β) b κ ∧
        (∀ R : ℝ, R₀ ≤ R → family β K (some R) (G β,H β) b κ) ∧
        ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          family β K (some (radialMagneticRadius (hN.trans hn) β.property.1 hU hmin))
            (G β,H β) b κ := by
  obtain ⟨M, hM⟩ := hJ.exists_bound_of_continuousOn (hG.abs.add hH.abs).continuousOn
  obtain ⟨hρ,hgap⟩ := margin_spec J hJ
  obtain ⟨b,hb,hD,A,hA,K₀,hK₀,hball⟩ := uniform_ball (margin J) |M| D hρ (abs_nonneg _)
  obtain ⟨_,_,R₀,hR₀,hr⟩ := exists_saturating_bessel_parameters J hJ.closure
  obtain ⟨N,hN,hnR⟩ := exists_uniform_magneticRadius_ge R₀ (zero_lt_one.trans_le hR₀)
  refine ⟨b,hb,hD,A,hA,K₀,hK₀,R₀,hR₀,N,hN,?_⟩
  intro K hK κ
  refine ⟨(hball K hK).1, ?_⟩
  intro β hβ
  have ha : |G β| + |H β| ≤ |M| :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hM β hβ).trans (le_abs_self M)))
  have ht := fun r => (hball K hK).2 β r (hgap β hβ)
  have hrad (R : ℝ) (hR : R₀ ≤ R) : family β K (some R) (G β,H β) b κ :=
    ht (some R)
      (fun t he => Option.some.inj he ▸ ⟨hR₀.trans hR, (hr β hβ _ (Or.inl rfl)).2.2 R hR⟩)
      (fun t he => Option.some.inj he ▸ ⟨hR₀.trans hR, (hr β hβ _ (Or.inr rfl)).2.2 R hR⟩)
      _ ha
  exact ⟨ht none (fun _ he => nomatch he) (fun _ he => nomatch he) _ ha, hrad,
    fun n hn U hU hmin => hrad _ (hnR β n hn U hU hmin)⟩

end GiantVortex.RightTail
end
