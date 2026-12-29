module

public import GiantVortex.RadialWeberFactorConvergence
public import GiantVortex.RadialWeberFactorDerivativeConvergence
public import GiantVortex.RadialWeberEndpointMomentumJet
public import GiantVortex.FiniteWeberModelJetConvergence
public import GiantVortex.ScalarFactorJetLimit
import Mathlib.Tactic.NormNum

/-! Both actual endpoint jets of the intrinsic finite recessive frame
converge to the positive normalized limiting branch. The proof consumes
actual value and differentiated-Volterra comparisons and model jets. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_frame_jet_convergence (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
    ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
    ∀ βs : ℕ → Ioo (0 : ℝ) 4, (∀ j, βs j ∈ J) →
    ∀ β ∈ J, Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)) →
    ∀ n : ℕ → ℕ, ∀ hn : (∀ j, 2 ≤ n j), Tendsto n atTop atTop →
    ∀ U : ℕ → (ℝ → ℝ) × (ℝ → ℝ),
    ∀ hU : (∀ j, RadialAdmissible (n j) (βs j) (U j)),
    ∀ hmin : (∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V),
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
    let Φ : ℕ → ℝ → ℝ := fun j η => (U j).1 (R j - η)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    let p : ℕ → ℝ → ℝ := fun j η =>
      Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
    let q := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
    ∀ d g : ℕ → ℝ → ℝ,
    (∀ j, ContDiffOn ℝ 2 (d j) (Icc L (T j)) ∧ ContDiffOn ℝ 2 (g j) (Icc L (T j))) →
    (∀ j η, η ∈ Icc L (T j) →
      derivWithin (derivWithin (d j) (Icc L (T j))) (Icc L (T j)) η =
          (p j η ^ 2 + (βs j : ℝ) * Φ j η ^ 2) * d j η ∧
      derivWithin (derivWithin (g j) (Icc L (T j))) (Icc L (T j)) η =
          (p j η ^ 2 + (βs j : ℝ) * Φ j η ^ 2) * g j η) →
    (∀ j, d j (T j) = FiniteWeber.model (p j) L (-1) 1 (T j) ∧
      derivWithin (d j) (Icc L (T j)) (T j) =
        derivWithin (FiniteWeber.model (p j) L (-1) 1) (Icc L (T j)) (T j) ∧
      d j L * derivWithin (g j) (Icc L (T j)) L - derivWithin (d j) (Icc L (T j)) L * g j L = 1) →
    ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Ici L) → (∀ x ∈ Ici L, 0 < u x) →
      (∀ x ∈ Ici L, derivWithin (derivWithin u (Ici L)) (Ici L) x =
        ((interfaceOrbit β).2 (-x) ^ 2 - (β : ℝ) + (β : ℝ) * (interfaceOrbit β).1 (-x) ^ 2) * u x) →
      Tendsto (fun x => u x / FiniteWeber.model q L (-1) 1 x) atTop (𝓝 1) →
      Tendsto (fun j => d j L) atTop (𝓝 (u L)) ∧
        Tendsto (fun j => derivWithin (d j) (Icc L (T j)) L) atTop
          (𝓝 (derivWithin u (Ici L) L)) := by
  obtain ⟨L₁, hL₁, hfactor⟩ := exists_cutoff_frame_factor_convergence J hJ hJord
  obtain ⟨L₂, _hL₂, hfactorp⟩ := exists_cutoff_frame_factor_derivative_convergence J hJ hJord
  obtain ⟨L₃, _hL₃, hmomentump⟩ := exists_cutoff_endpoint_momentum_jet_convergence J hJ hJord
  obtain ⟨L₄, _hL₄, C, _hC, hbase⟩ := exists_uniform_localized_defect_tail J hJ hJord
  refine ⟨max L₁ (max L₂ (max L₃ L₄)), hL₁.trans (le_max_left _ _), ?_⟩
  intro α L hL βs hβJ β hβJlim hβ n hn hninf U hU hmin
  dsimp only
  intro d g hC2 hODE hterminal u hu hupos huODE hunorm
  have hLone : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLtwo : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLthree : L₃ ≤ L := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLfour : L₄ ≤ L := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL2 : 2 ≤ L := hL₁.trans hLone
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
  let p : ℕ → ℝ → ℝ := fun j η => Real.sqrt
    (((n j : ℝ) / (R j - η) * (U j).2 (R j - η)) ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
  let q := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
  have hf := (hfactor α L hLone βs hβJ β hβJlim hβ n hn hninf U hU hmin
    d g hC2 hODE hterminal u hu hupos huODE hunorm L).tendsto_at ⟨le_rfl, le_rfl⟩
  have hfp := hfactorp α L hLtwo βs hβJ β hβJlim hβ n hn hninf U hU hmin
    d g hC2 hODE hterminal u hu hupos huODE hunorm
  have hp := (tendstoUniformlyOn_canonical_momentum J hJ βs hβJ β hβ n hn hninf U hU hmin
    L (zero_le_two.trans hL2) L).tendsto_at ⟨le_rfl, le_rfl⟩
  have hpp := hmomentump α L hLthree βs hβJ β hβ n hn hninf U hU hmin
  have hcanon : InterfaceSolution β (interfaceOrbit β) := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hqc : Continuous q := Real.continuous_sqrt.comp
    (((hcanon.2.1.continuous.comp continuous_neg).pow 2).sub continuous_const)
  have hq2 : ContDiffOn ℝ 2 q (Ici L) := (InterfaceWKB.limiting_momentum_properties β hL2).1
  have hq0 : ∀ x ∈ Ici L, 0 < q x :=
    fun x hx => ((InterfaceWKB.limiting_momentum_properties β hL2).2 x hx).1
  have hdata : ∀ᶠ j in atTop, L < T j ∧ ContDiffOn ℝ 2 (p j) (Icc L (T j)) ∧
      ∀ x ∈ Icc L (T j), 0 < p j x := by
    obtain ⟨N, _hN, hactual⟩ := hbase α L hLfour (L + 1) (lt_add_one L).le
    filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
    obtain ⟨hMT, _hTR, hpc, _hΦ, hpos, _htail⟩ :=
      hactual (βs j) (hβJ j) (n j) hj (U j) (hU j) (hmin j)
    exact ⟨(lt_add_one L).trans hMT, hpc, hpos⟩
  have hmodels := FiniteWeber.model_jets_tendsto hqc hq2 hq0 hp hpp hdata
  refine ⟨FiniteWeber.value_tendsto_of_factor hp (hq0 L le_rfl) hf, ?_⟩
  apply ScalarFactorJetLimit.derivative_tendsto_of_factors
    (hu.differentiableOn (by norm_num) L le_rfl)
    ((TerminalWKB.contDiffOn_model_on (uniqueDiffOn_Ici L) hqc hq2 hq0 L (-1) 1).differentiableOn
      (by norm_num) L le_rfl)
    (FiniteWeberModelKernel.model_pos zero_lt_one (hq0 L le_rfl)).ne'
    ?_ hmodels.1 hmodels.2 hf hfp
  filter_upwards [hdata] with j hj
  have hx : L ∈ Icc L (T j) := ⟨le_rfl, hj.1.le⟩
  exact ⟨(hC2 j).1.differentiableOn (by norm_num) L hx,
    (FiniteWeber.contDiffOn_model (p j) (-1) 1 hj.1 hj.2.1 hj.2.2).differentiableOn (by norm_num) L hx,
    (FiniteWeberModelKernel.model_pos zero_lt_one (hj.2.2 L hx)).ne'⟩

end GiantVortex.RadialFiniteWeber
end
