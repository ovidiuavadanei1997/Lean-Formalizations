module

public import GiantVortex.RadialWeberSymbolJetConvergence
public import GiantVortex.WeberDefectFormulaConvergence
public import GiantVortex.WithinJetRestriction
import Mathlib.Tactic.NormNum

/-! Uniform convergence of the actual expanded finite defect to the actual
half-line defect. The two limiting jets are transported from the fixed window
to the original right ray, without changing either endpoint derivative. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem tendstoUniformlyOn_canonical_defect
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, βs j ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Φ : ℕ → ℝ → ℝ := fun j η => (U j).1 (R j - η)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    let p : ℕ → ℝ → ℝ := fun j η =>
      Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
    let q : ℝ → ℝ := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
    ∀ L : ℝ, 2 ≤ L → ∀ M : ℝ, L < M →
      TendstoUniformlyOn
        (fun j η => (βs j : ℝ) * Φ j η ^ 2 -
          (3 / 4 : ℝ) * (derivWithin (p j) (Icc L M) η) ^ 2 / (p j η) ^ 2 +
          (1 / 2 : ℝ) * derivWithin (derivWithin (p j) (Icc L M)) (Icc L M) η / p j η)
        (fun η => (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
          (3 / 4 : ℝ) * (derivWithin q (Ici L) η) ^ 2 / (q η) ^ 2 +
          (1 / 2 : ℝ) * derivWithin (derivWithin q (Ici L)) (Ici L) η / q η)
        atTop (Icc L M) := by
  let q : ℝ → ℝ := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
  dsimp only
  intro L hL M hLM
  have hs : UniqueDiffOn ℝ (Icc L M) := uniqueDiffOn_Icc hLM
  have hqr : ContDiffOn ℝ 2 q (Ici L) :=
    (InterfaceWKB.limiting_momentum_properties β hL).1
  have hq : ContDiffOn ℝ 2 q (Icc L M) := hqr.mono (fun _ hx => hx.1)
  have hq₁ : ContDiffOn ℝ 1 (derivWithin q (Icc L M)) (Icc L M) :=
    hq.derivWithin hs (by norm_num)
  have hq₂ : ContDiffOn ℝ 0 (derivWithin (derivWithin q (Icc L M)) (Icc L M)) (Icc L M) :=
    hq₁.derivWithin hs (by norm_num)
  have hc : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hΦ := (RadialCompactness.tendstoUniformlyOn_inward_canonical_jets
    J hJ βs hβJ β hβ n hn hninf U hU hmin L (zero_le_two.trans hL) M 0 (by norm_num)).1
  simp only [iteratedDeriv_zero] at hΦ
  have hP := tendstoUniformlyOn_canonical_momentum
    J hJ βs hβJ β hβ n hn hninf U hU hmin L (zero_le_two.trans hL) M
  have hPjets := tendstoUniformlyOn_canonical_symbol_jets
    J hJ βs hβJ β hβ n hn hninf U hU hmin L hL M hLM
  have hE := WeberSymbolConvergence.defect isCompact_Icc hΦ hP hPjets.1 hPjets.2 hβ
    (hc.1.continuous.comp continuous_neg).continuousOn hq.continuousOn hq₁.continuousOn hq₂.continuousOn
    (fun η hη => ((InterfaceWKB.limiting_momentum_properties β hL).2 η hη.1).1.ne')
  apply hE.congr_right
  intro η hη
  have he := WithinJetRestriction.first_second_jets_restrict
    (show Icc L M ⊆ Ici L from fun _ hx => hx.1) hs (uniqueDiffOn_Ici L) hqr hη
  change (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
      (3 / 4 : ℝ) * (derivWithin q (Icc L M) η) ^ 2 / (q η) ^ 2 +
      (1 / 2 : ℝ) * derivWithin (derivWithin q (Icc L M)) (Icc L M) η / q η = _
  rw [he.1, he.2]

end GiantVortex.RadialFiniteWeber
end
