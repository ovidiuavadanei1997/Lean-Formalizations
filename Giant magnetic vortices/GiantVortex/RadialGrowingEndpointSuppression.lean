module

public import GiantVortex.RadialRecessiveFiniteBounds
public import GiantVortex.RadialWeberEndpointMomentumJet
public import GiantVortex.RadialWeberMomentumConvergence
public import GiantVortex.WeberActionLowerBound
public import GiantVortex.FiniteWeberRobinJet
public import GiantVortex.GrowingEndpointSuppression
import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Actual growing endpoint suppression using only the unconditional
absolute-selection estimate, the quadratic action lower bound and the exact
initial Robin jet. No recessive coefficient limit or relative estimate is used. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem exists_cutoff_growing_endpoint_suppression (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact J) (hJord : OrdConnected J) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
    ∀ α : Ioo (0 : ℝ) 1, ∀ L : ℝ, L₀ ≤ L →
    ∀ βs : ℕ → Ioo (0 : ℝ) 4, (∀ j, βs j ∈ J) →
    ∀ β : Ioo (0 : ℝ) 4, Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)) →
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
      derivWithin (g j) (Icc L (T j)) L * FiniteWeber.model (p j) L 1 (1 / 2) L =
        g j L * derivWithin (FiniteWeber.model (p j) L 1 (1 / 2)) (Icc L (T j)) L ∧
      d j L * derivWithin (g j) (Icc L (T j)) L - derivWithin (d j) (Icc L (T j)) L * g j L = 1) →
    let Ψ := fun j η => Real.sqrt (R j - η) * Φ j η
    let B := fun j => d j L * derivWithin (Ψ j) (Icc L (T j)) L -
      derivWithin (d j) (Icc L (T j)) L * Ψ j L
    Tendsto (fun j => (Real.sqrt (R j))⁻¹ * |B j| *
      (|g j L| + |derivWithin (g j) (Icc L (T j)) L|)) atTop (𝓝 0) := by
  obtain ⟨L₁, _hL₁, c, hc, K₁, hK₁, hfinite⟩ := exists_recessive_finite_bounds J hJ hJord
  obtain ⟨L₂, _hL₂, _c₂, _hc₂, K₂, hK₂, hsymbol⟩ := exists_recessive_symbol_data J hJ hJord
  obtain ⟨L₃, _hL₃, hmomentump⟩ := exists_cutoff_endpoint_momentum_jet_convergence J hJ hJord
  refine ⟨max 2 (max L₁ (max L₂ L₃)), le_max_left _ _, ?_⟩
  intro α L hL βs hβJ β hβ n hn hninf U hU hmin
  dsimp only
  intro d g hC2 hODE hterminal
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLone : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLtwo : L₂ ≤ L := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLthree : L₃ ≤ L := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let T : ℕ → ℝ := fun j => R j ^ (α : ℝ)
  let p : ℕ → ℝ → ℝ := fun j η => Real.sqrt
    (((n j : ℝ) / (R j - η) * (U j).2 (R j - η)) ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
  let q := fun η => Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ))
  let κ := fun j => p j L - derivWithin (p j) (Icc L (T j)) L / (2 * p j L)
  have hR : ∀ j, 0 < R j := fun j =>
    ((radialMagneticRadius_characterization (hn j) (βs j).property.1 (hU j) (hmin j) (R j)).mpr rfl).1
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf
      (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
      (fun j => (βs j).property.2.le) U hU hmin
  have hTinf : Tendsto T atTop atTop := (tendsto_rpow_atTop α.property.1).comp hRinf
  have hp := (tendstoUniformlyOn_canonical_momentum J hJ βs hβJ β hβ n hn hninf U hU hmin
    L (zero_le_two.trans hL2) L).tendsto_at ⟨le_rfl, le_rfl⟩
  have hpp := hmomentump α L hLthree βs hβJ β hβ n hn hninf U hU hmin
  have hqL : 0 < q L := ((InterfaceWKB.limiting_momentum_properties β hL2).2 L le_rfl).1
  have hκ : Tendsto κ atTop (𝓝 (q L - derivWithin q (Ici L) L / (2 * q L))) :=
    hp.sub (hpp.div (hp.const_mul 2) (mul_ne_zero two_ne_zero hqL.ne'))
  apply GrowingEndpointSuppression.normalized_growing_jets_tendsto_zero
    (A := 12 * K₁ ^ 3) (c := c) (K := K₂) (α := (α : ℝ))
    (S := fun j => ∫ η in L..T j, p j η) (κ := κ) hR hRinf
    (by positivity) hc (zero_lt_one.trans_le hK₂) α.property.1 hκ
  obtain ⟨N₁, _hN₁, hfinite⟩ := hfinite α L hLone
  obtain ⟨N₂, _hN₂, hsymbol⟩ := hsymbol α L hLtwo
  filter_upwards [hninf.eventually (eventually_ge_atTop N₁), hninf.eventually (eventually_ge_atTop N₂),
    hTinf.eventually (eventually_ge_atTop (2 * L))] with j hj₁ hj₂ hlarge
  have hD : FiniteWeber.model (p j) L (-1) 1 =
      (fun η => (Real.sqrt (p j η))⁻¹ * Real.exp (-(∫ s in L..η, p j s))) := by
    funext η
    simp only [FiniteWeber.model, FiniteWeber.action, one_mul, neg_one_mul]
  have hG : FiniteWeber.model (p j) L 1 (1 / 2) =
      (fun η => (1 / 2 : ℝ) * (Real.sqrt (p j η))⁻¹ * Real.exp (∫ s in L..η, p j s)) := by
    funext η
    simp only [FiniteWeber.model, FiniteWeber.action, one_mul]
  have hnorm : d j (T j) = FiniteWeber.model (p j) L (-1) 1 (T j) ∧
      derivWithin (d j) (Icc L (T j)) (T j) =
        derivWithin (FiniteWeber.model (p j) L (-1) 1) (Icc L (T j)) (T j) ∧
      derivWithin (g j) (Icc L (T j)) L * FiniteWeber.model (p j) L 1 (1 / 2) L =
        g j L * derivWithin (FiniteWeber.model (p j) L 1 (1 / 2)) (Icc L (T j)) L ∧
      d j L * derivWithin (g j) (Icc L (T j)) L -
        derivWithin (d j) (Icc L (T j)) L * g j L = 1 := hterminal j
  rw [hD, hG] at hnorm
  have hF := hfinite (βs j) (hβJ j) (n j) hj₁ (U j) (hU j) (hmin j) (d j) (g j)
    (hC2 j).1 (hC2 j).2 (hODE j)
    hnorm
  obtain ⟨hLT, _hTR, hpc, _hΦ, hraw⟩ := hsymbol (βs j) (hβJ j) (n j) hj₂ (U j) (hU j) (hmin j)
  have hx : L ∈ Icc L (T j) := ⟨le_rfl, hLT.le⟩
  have hpos : ∀ η ∈ Icc L (T j), 0 < p j η := fun η hη =>
    zero_lt_one.trans_le (hraw η hη).2.2.1
  have hg : 0 < g j L := (hF.2.2.2.1 L hx).2.2.2.1
  refine ⟨hg.le, FiniteWeber.growing_robin_jet hLT hpc hpos (hterminal j).2.2.1, ?_, hF.2.2.2.2⟩
  exact FiniteWeber.quadratic_action_lower_bound (zero_le_two.trans hL2) hLT.le hlarge
    (zero_lt_one.trans_le hK₂) hpc.continuousOn (fun η hη => (hraw η hη).2.2.2.1)

end GiantVortex.RadialFiniteWeber
end
