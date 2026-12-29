module

public import GiantVortex.RadialWeberLocalSymbolData
public import GiantVortex.RadialClosedMagneticJetConvergence
public import GiantVortex.RadialWeberSymbolFormulas
public import GiantVortex.InterfaceWKBSymbolFormulas
import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.NormNum

/-! Actual first and second finite momentum jets converge on a fixed
closed window. Their formulas and every convergence input are produced. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem tendstoUniformlyOn_canonical_symbol_jets
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, βs j ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    let p : ℕ → ℝ → ℝ := fun j η =>
      Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
    let q : ℝ → ℝ := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
    ∀ L : ℝ, 2 ≤ L → ∀ M : ℝ, L < M →
      TendstoUniformlyOn (fun j => derivWithin (p j) (Icc L M))
        (derivWithin q (Icc L M)) atTop (Icc L M) ∧
      TendstoUniformlyOn (fun j => derivWithin (derivWithin (p j) (Icc L M)) (Icc L M))
        (derivWithin (derivWithin q (Icc L M)) (Icc L M)) atTop (Icc L M) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
  let p : ℕ → ℝ → ℝ := fun j η =>
    Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
  let g : ℝ → ℝ := fun η => (interfaceOrbit β).2 (-η)
  let q : ℝ → ℝ := fun η => Real.sqrt (g η ^ 2 - (β : ℝ))
  dsimp only
  intro L hL M hLM
  have hs : UniqueDiffOn ℝ (Icc L M) := uniqueDiffOn_Icc hLM
  have hc : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hg : ContDiffOn ℝ 2 g (Icc L M) := (hc.2.1.comp contDiff_id.neg).contDiffOn
  have hq : ContDiffOn ℝ 2 q (Icc L M) :=
    (InterfaceWKB.limiting_momentum_properties β hL).1.mono (fun _ hx => hx.1)
  have hqpos (η : ℝ) (hη : η ∈ Icc L M) : 0 < q η :=
    ((InterfaceWKB.limiting_momentum_properties β hL).2 η hη.1).1
  have hqeq (η : ℝ) (hη : η ∈ Icc L M) : q η ^ 2 = g η ^ 2 - (β : ℝ) :=
    Real.sq_sqrt (Real.sqrt_pos.mp (hqpos η hη)).le
  have hg₁ : ContDiffOn ℝ 1 (derivWithin g (Icc L M)) (Icc L M) :=
    hg.derivWithin hs (by norm_num)
  have hg₂ : ContDiffOn ℝ 0 (derivWithin (derivWithin g (Icc L M)) (Icc L M)) (Icc L M) :=
    hg₁.derivWithin hs (by norm_num)
  have hq₁ : ContDiffOn ℝ 1 (derivWithin q (Icc L M)) (Icc L M) :=
    hq.derivWithin hs (by norm_num)
  have hlim (η : ℝ) (hη : η ∈ Icc L M) :=
    InterfaceWKB.symbol_derivative_formulas hs hq hg hqeq hη (hqpos η hη).ne'
  have hdata := eventually_canonical_local_symbol_data J hJ βs hβJ β hβ n hn hninf U hU hmin L hL M
  have hfin : ∀ᶠ j in atTop, ∀ η ∈ Icc L M,
      derivWithin (p j) (Icc L M) η =
        (Γ j η * derivWithin (Γ j) (Icc L M) η - 1 / (4 * (R j - η) ^ 3)) / p j η ∧
      derivWithin (derivWithin (p j) (Icc L M)) (Icc L M) η =
        ((derivWithin (Γ j) (Icc L M) η) ^ 2 +
          Γ j η * derivWithin (derivWithin (Γ j) (Icc L M)) (Icc L M) η -
          3 / (4 * (R j - η) ^ 4) - (derivWithin (p j) (Icc L M) η) ^ 2) / p j η := by
    filter_upwards [hdata] with j hj
    change M < R j ∧ ContDiffOn ℝ 2 (Γ j) (Icc L M) ∧
      ContDiffOn ℝ 2 (p j) (Icc L M) ∧ ∀ η ∈ Icc L M, 0 < p j η at hj
    intro η hη
    exact radial_symbol_derivative_formulas hs hj.2.2.1 hj.2.1
      (fun x hx => (sub_pos.mpr (hx.2.trans_lt hj.1)).ne')
      (fun x hx => Real.sq_sqrt (Real.sqrt_pos.mp (hj.2.2.2 x hx)).le) hη (hj.2.2.2 η hη).ne'
  have hG : TendstoUniformlyOn Γ g atTop (Icc L M) := by
    simpa only [iteratedDeriv_zero] using
      (RadialCompactness.tendstoUniformlyOn_inward_canonical_jets
        J hJ βs hβJ β hβ n hn hninf U hU hmin L (zero_le_two.trans hL) M 0 (by norm_num)).2
  have hGjets := tendstoUniformlyOn_closed_magnetic_jets
    J hJ βs hβJ β hβ n hn hninf U hU hmin L (zero_le_two.trans hL) M hLM
  have hP : TendstoUniformlyOn p q atTop (Icc L M) :=
    tendstoUniformlyOn_canonical_momentum J hJ βs hβJ β hβ n hn hninf U hU hmin
      L (zero_le_two.trans hL) M
  have hR (j : ℕ) : 0 < R j :=
    ((radialMagneticRadius_characterization (hn j) (βs j).property.1 (hU j) (hmin j) (R j)).mpr rfl).1
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf
      (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
      (fun j => (βs j).property.2.le) U hU hmin
  have h3 := ProfileCompactness.tendstoUniformlyOn_inward_inverse_power
    R hR hRinf L M (1 / 4) 3 (by norm_num)
  have h4 := ProfileCompactness.tendstoUniformlyOn_inward_inverse_power
    R hR hRinf L M (3 / 4) 4 (by norm_num)
  simp only [div_div] at h3 h4
  have hfirstFormula := WeberSymbolConvergence.first_jet isCompact_Icc hG hGjets.1 hP h3
    hg.continuousOn hg₁.continuousOn hq.continuousOn (fun η hη => (hqpos η hη).ne')
  have hfirst : TendstoUniformlyOn (fun j => derivWithin (p j) (Icc L M))
      (derivWithin q (Icc L M)) atTop (Icc L M) :=
    (hfirstFormula.congr (hfin.mono fun j hj η hη => (hj η hη).1.symm)).congr_right
      (fun η hη => (hlim η hη).1.symm)
  have hsecondFormula := WeberSymbolConvergence.second_jet isCompact_Icc hG hGjets.1 hGjets.2 hP hfirst h4
    hg.continuousOn hg₁.continuousOn hg₂.continuousOn hq.continuousOn hq₁.continuousOn
    (fun η hη => (hqpos η hη).ne')
  have hsecond : TendstoUniformlyOn
      (fun j => derivWithin (derivWithin (p j) (Icc L M)) (Icc L M))
      (derivWithin (derivWithin q (Icc L M)) (Icc L M)) atTop (Icc L M) :=
    (hsecondFormula.congr (hfin.mono fun j hj η hη => (hj η hη).2.symm)).congr_right
      (fun η hη => (hlim η hη).2.symm)
  exact ⟨hfirst, hsecond⟩

end GiantVortex.RadialFiniteWeber
end
