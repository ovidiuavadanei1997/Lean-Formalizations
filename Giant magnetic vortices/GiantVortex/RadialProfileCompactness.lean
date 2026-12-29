module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.ExpandingProfileCompactness
import GiantVortex.RadialUniformLocalC2
import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.Linarith

/-! Every cofinal sequence of actual radial minimizers with couplings bounded
away from zero has a common subsequence converging in the four value/velocity
coordinates on every fixed translated interval. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialCompactness

theorem exists_subseq_uniform_states
    (b : ℝ) (hb : 0 < b)
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (β : ℕ → ℝ) (hβb : ∀ j, b ≤ β j) (hβ4 : ∀ j, β j ≤ 4)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (β j) (U j))
    (hmin : ∀ j, ∀ V, RadialAdmissible (n j) (β j) V →
      radialEnergy (n j) (β j) (U j) ≤ radialEnergy (n j) (β j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (hb.trans_le (hβb j)) (hU j) (hmin j)
    let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
    let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
    ∃ W : C(ℝ, Fin 4 → ℝ), ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∀ T : ℝ, TendstoUniformlyOn
        (fun j y => (![Φ (κ j) y, deriv (Φ (κ j)) y,
          Γ (κ j) y, deriv (Γ (κ j)) y] : Fin 4 → ℝ))
        (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T) := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (hb.trans_le (hβb j)) (hU j) (hmin j)
  let Φ : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
  let Γ : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
  have hR (j : ℕ) :=
    (radialMagneticRadius_characterization (hn j) (hb.trans_le (hβb j)) (hU j) (hmin j) (R j)).mpr rfl
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf β
      (fun j => hb.trans_le (hβb j)) 4 (by norm_num) hβ4 U hU hmin
  have hreg (j : ℕ) : ContDiffOn ℝ 2 (U j).1 (Ioi 0) ∧
      ContDiffOn ℝ 2 (U j).2 (Ioi 0) :=
    let h := RadialVariation.classical_equations_of_minimum ((Nat.le_succ 1).trans (hn j)) (hU j) (hmin j)
    ⟨h.1,h.2.1⟩
  have hΦ (j : ℕ) : ContDiffOn ℝ 2 (Φ j) (Ioi (-R j)) := by
    intro y hy
    exact (RadialTranslationCalculus.contDiffAt_translate (hreg j).1
      (by linarith only [mem_Ioi.mp hy] : 0 < R j + y)).contDiffWithinAt
  have hΓ (j : ℕ) : ContDiffOn ℝ 2 (Γ j) (Ioi (-R j)) := by
    intro y hy
    exact (RadialTranslationCalculus.contDiffAt_weighted_translate (hreg j).2
      (by linarith only [mem_Ioi.mp hy] : 0 < R j + y)).contDiffWithinAt
  apply ProfileCompactness.exists_subseq_of_expanding_c2_bounds R (fun j => (hR j).1) hRinf Φ Γ hΦ hΓ
  intro T hT
  obtain ⟨C,hC,N,_hN,hbound⟩ := RadialCore.exists_uniform_translated_c2_bounds b hb T hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hninf.eventually (eventually_ge_atTop N)] with j hj
  exact (hbound (n j) hj (β j) (hβb j) (hβ4 j) (U j) (hU j) (hmin j)
    (R j) (hR j).1 (hR j).2).2.2.2.2

end GiantVortex.RadialCompactness
end
