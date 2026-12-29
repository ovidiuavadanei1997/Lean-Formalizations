module

public import GiantVortex.RadialTranslatedWeakSigns
public import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.Linarith

/-! Weak-sign passage for actual cofinal radial minimizer families, including
varying positive couplings with a common upper bound. Radius escape is proved. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialLimit

/-- The canonical-radius local limits of actual full minimizers inherit all
five weak signs. The coupling may vary with the sequence index. -/
theorem weak_signs_of_radial_local_limit
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (β : ℕ → ℝ) (hβ : ∀ j, 0 < β j) (B : ℝ) (hB : 0 ≤ B)
    (hβB : ∀ j, β j ≤ B) (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (β j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (β j) V →
      radialEnergy (n j) (β j) (U j) ≤ radialEnergy (n j) (β j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (hβ j) (hU j) (hmin j)
    let Φn : ℕ → ℝ → ℝ := fun j y => (U j).1 (R j + y)
    let Γn : ℕ → ℝ → ℝ := fun j y => (n j : ℝ) / (R j + y) * (U j).2 (R j + y)
    ∀ Φ Γ : ℝ → ℝ,
      (∀ y, Tendsto (fun j => Φn j y) atTop (𝓝 (Φ y))) →
      (∀ y, Tendsto (fun j => deriv (Φn j) y) atTop (𝓝 (deriv Φ y))) →
      (∀ y, Tendsto (fun j => Γn j y) atTop (𝓝 (Γ y))) →
      (∀ y, Tendsto (fun j => deriv (Γn j) y) atTop (𝓝 (deriv Γ y))) →
      ∀ y, 0 ≤ Φ y ∧ Φ y ≤ 1 ∧ 0 ≤ deriv Φ y ∧ 0 ≤ Γ y ∧ deriv Γ y ≤ 0 := by
  dsimp only
  intro Φ Γ hΦlim hΦdlim hΓlim hΓdlim y
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (hβ j) (hU j) (hmin j)
  have hR : Tendsto R atTop atTop := RadialCore.tendsto_magneticRadius_of_degrees n hn hninf β hβ B hB hβB U hU hmin
  have hphysical : ∀ᶠ j in atTop, 0 < R j + y :=
    (hR.eventually (eventually_gt_atTop (-y))).mono fun j hj => by linarith only [hj]
  have hsigns : ∀ᶠ j in atTop,
      0 ≤ (U j).1 (R j + y) ∧ (U j).1 (R j + y) ≤ 1 ∧
      0 ≤ deriv (fun t => (U j).1 (R j + t)) y ∧
      0 ≤ (n j : ℝ) / (R j + y) * (U j).2 (R j + y) ∧
      deriv (fun t => (n j : ℝ) / (R j + t) * (U j).2 (R j + t)) y ≤ 0 :=
    hphysical.mono fun j hj => translated_weak_signs_of_minimum (le_trans (by decide : 1 ≤ 2) (hn j)) (hβ j) (hU j) (hmin j) hj
  exact ⟨ge_of_tendsto (hΦlim y) (hsigns.mono fun _ h => h.1),
    le_of_tendsto (hΦlim y) (hsigns.mono fun _ h => h.2.1),
    ge_of_tendsto (hΦdlim y) (hsigns.mono fun _ h => h.2.2.1),
    ge_of_tendsto (hΓlim y) (hsigns.mono fun _ h => h.2.2.2.1),
    le_of_tendsto (hΓdlim y) (hsigns.mono fun _ h => h.2.2.2.2)⟩

end GiantVortex.RadialLimit
end
