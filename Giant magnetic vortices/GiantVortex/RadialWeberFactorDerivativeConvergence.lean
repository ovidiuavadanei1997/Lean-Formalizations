module

public import GiantVortex.RadialWeberFrameVolterraData
public import GiantVortex.InterfaceWKBVolterraRepresentation
public import GiantVortex.RadialWeberMovingDefectConvergence
public import GiantVortex.TerminalWKBFiniteRayConvergence
public import GiantVortex.TerminalWKBSlopeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Endpoint derivative convergence for the actual normalized finite frames.
The differentiated Volterra kernels and both derivative tails are consumed;
within derivatives stay on the original moving interval and limiting ray. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_frame_factor_derivative_convergence (J : Set (Ioo (0 : ℝ) 4))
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
      Tendsto (fun j => derivWithin (fun x => d j x / FiniteWeber.model (p j) L (-1) 1 x)
        (Icc L (T j)) L) atTop
        (𝓝 (derivWithin (fun x => u x / FiniteWeber.model q L (-1) 1 x) (Ici L) L)) := by
  obtain ⟨L₁, hL₁, C₁, hC₁, hfinite⟩ := exists_cutoff_frame_volterra_data J hJ hJord
  obtain ⟨L₂, _hL₂, C₂, hC₂, hlimiting⟩ := InterfaceWKB.exists_uniform_volterra_representation
    J (by simpa only [hJ.isClosed.closure_eq] using hJ)
  obtain ⟨L₃, _hL₃, hdefect⟩ := exists_cutoff_moving_defect_convergence J hJ hJord
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), ?_⟩
  intro α L hL βs hβJ β hβJlim hβ n hn hninf U hU hmin
  dsimp only
  intro d g hC2 hODE hterminal u hu hupos huODE hunorm
  have hLone : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLtwo : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLthree : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL2 : 2 ≤ L := hL₁.trans hLone
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
  let Φ : ℕ → ℝ → ℝ := fun j η => (U j).1 (R j - η)
  let p : ℕ → ℝ → ℝ := fun j η => Real.sqrt
    (((n j : ℝ) / (R j - η) * (U j).2 (R j - η)) ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
  let E := fun j η => (βs j : ℝ) * Φ j η ^ 2 -
    (3 / 4 : ℝ) * (derivWithin (p j) (Icc L (T j)) η) ^ 2 / (p j η) ^ 2 +
    (1 / 2 : ℝ) * derivWithin (derivWithin (p j) (Icc L (T j))) (Icc L (T j)) η / p j η
  let q := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
  let H := fun η => (β : ℝ) * (interfaceOrbit β).1 (-η) ^ 2 -
    (3 / 4 : ℝ) * (derivWithin q (Ici L) η) ^ 2 / q η ^ 2 +
    (1 / 2 : ℝ) * derivWithin (derivWithin q (Ici L)) (Ici L) η / q η
  obtain ⟨hqc, hqpos, hHc, htail, v, hv, _hv2, huv, hvfix, hvderiv, hvbound⟩ :=
    hlimiting L hLtwo β hβJlim u hu hupos huODE hunorm
  have hpconv : ∀ M, L ≤ M → TendstoUniformlyOn p (TerminalWKB.rightExtension L q) atTop (Icc L M) := by
    intro M _hM
    exact (tendstoUniformlyOn_canonical_momentum J hJ βs hβJ β hβ n hn hninf U hU hmin
      L (zero_le_two.trans hL2) M).congr_right
        (fun _ hx => (TerminalWKB.rightExtension_eq q hx.1).symm)
  have hEconv : ∀ M, L ≤ M → TendstoUniformlyOn E (TerminalWKB.rightExtension L H) atTop (Icc L M) := by
    intro M _hM
    have ht := hdefect α L hLthree (max M (L + 1))
      ((lt_add_one L).trans_le (le_max_right _ _)) βs hβJ β hβ n hn hninf U hU hmin
    exact (ht.mono (Icc_subset_Icc le_rfl (le_max_left _ _))).congr_right
      (fun _ hx => (TerminalWKB.rightExtension_eq H hx.1).symm)
  have hr : Tendsto (fun M : ℝ => (C₁ + C₂) / M ^ 2) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_div_atTop (C₁ + C₂)
  have htailbound : ∀ M, L ≤ M →
      (∫ s in Ici M, |TerminalWKB.rightExtension L H s| / TerminalWKB.rightExtension L q s) ≤
        (C₁ + C₂) / M ^ 2 := by
    intro M hM
    have hh : C₂ / (2 * M ^ 2) ≤ C₂ / M ^ 2 := by
      have hnonneg : 0 ≤ C₂ / M ^ 2 := div_nonneg hC₂.le (sq_nonneg M)
      rw [← div_div C₂ 2 (M ^ 2), div_right_comm]
      linarith only [hnonneg]
    exact (htail M hM).2.trans (hh.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (sq_nonneg M)))
  have hdata := hfinite α L hLone βs hβJ n hn hninf U hU hmin d g hC2 hODE hterminal
  have hconv (K : ℝ) := TerminalWKB.tendstoUniformlyOn_finite_corrections (K := K)
    hqc hqpos hHc hv (htail L le_rfl).1 (fun s _ => hvbound s) hvfix hpconv hEconv hr htailbound
    (fun M hM => by
      filter_upwards [hdata M hM] with j hj
      obtain ⟨hT, hpc, hEc, hfc, hpos, hb, hfix, hm, ht⟩ := hj
      exact ⟨hT, hpc, hEc, hfc, hpos, hb, hfix, hm, ht.trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (sq_nonneg M))⟩)
  have hslope := TerminalWKB.terminalSlope_tendsto_raySlope
    hqc hqpos hHc hv (htail L le_rfl).1 (fun s _ => hvbound s)
    hpconv hEconv (fun M _ => hconv M) hr htailbound
    (fun M hM => by
      filter_upwards [hdata M hM] with j hj
      obtain ⟨hT, hpc, hEc, hfc, hpos, hb, _hfix, _hm, ht⟩ := hj
      exact ⟨hT, hpc, hEc, hfc, hpos, hb, ht.trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (sq_nonneg M))⟩)
  have hratio : EqOn v (fun x => u x / FiniteWeber.model q L (-1) 1 x) (Ici L) := by
    intro x hx
    dsimp only
    rw [huv x hx]
    exact (mul_div_cancel_left₀ (v x) (InterfaceWKB.limiting_model_pos β hL2 hx).ne').symm
  have hlim : TerminalWKB.raySlope (TerminalWKB.rightExtension L q)
      (TerminalWKB.rightExtension L H) v L L =
      derivWithin (fun x => u x / FiniteWeber.model q L (-1) 1 x) (Ici L) L :=
    (hvderiv L le_rfl).symm.trans (derivWithin_congr hratio (hratio le_rfl))
  rw [hlim] at hslope
  apply hslope.congr'
  filter_upwards [hdata (L + 1) (lt_add_one L).le] with j hj
  obtain ⟨hT, hpc, hEc, hfc, hpos, _hb, hfix, _hm, _ht⟩ := hj
  have hLT : L < T j := (lt_add_one L).trans_le hT
  have hx : L ∈ Icc L (T j) := ⟨le_rfl, hLT.le⟩
  have hd := ((FiniteWeberVolterra.hasDerivWithinAt_terminalValue hpc hEc hfc hpos hx).const_add 1).congr_of_mem
    hfix hx
  exact (hd.derivWithin (uniqueDiffOn_Icc hLT L hx)).symm

end GiantVortex.RadialFiniteWeber
end
