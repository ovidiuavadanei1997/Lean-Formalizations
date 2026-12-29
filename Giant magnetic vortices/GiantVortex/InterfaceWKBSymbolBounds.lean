module

public import GiantVortex.InterfaceWKBWeightedData
public import GiantVortex.InterfaceWKBSymbol
public import GiantVortex.InterfaceWKBSymbolCalculus
public import GiantVortex.InterfaceWKBSymbolDerivativeBounds
public import GiantVortex.InterfaceWKBReflectionJets
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform bounds for both actual within derivatives of the limiting momentum. -/

public section
open Set Real
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_symbol_bounds (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ K A B : ℝ, 0 < K ∧ 0 < A ∧ 0 < B ∧
      ∀ β ∈ J, ∀ L : ℝ, 2 ≤ L → ∀ η ∈ Ici L,
        let p := fun t => sqrt ((interfaceOrbit β).2 (-t) ^ 2 - (β : ℝ))
        0 < p η ∧ η ≤ K * p η ∧
        |derivWithin p (Ici L) η| ≤ 4 ∧
        η * |derivWithin (derivWithin p (Ici L)) (Ici L) η| ≤ B ∧
        η ^ 2 * (interfaceOrbit β).1 (-η) ^ 2 ≤ A := by
  obtain ⟨k, G, A, hk, hG, hA, hd⟩ := exists_uniform_weighted_data J hJ
  refine ⟨2 / k, A, 20 * (2 / k) + 4 * G * A, by positivity, hA, by positivity,
    fun β hβ L hL η hη => ?_⟩
  exact
    let Γ := fun t => (interfaceOrbit β).2 (-t)
    let p := fun t => sqrt (Γ t ^ 2 - (β : ℝ))
    let hU : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    let hΓ : ContDiffOn ℝ 2 Γ (Ici L) := (hU.2.1.comp contDiff_id.neg).contDiffOn
    let hp := limiting_momentum_properties β hL
    let hη₁ : 1 ≤ η := (by norm_num : (1 : ℝ) ≤ 2).trans (hL.trans hη)
    let hb := hd β hβ η hη₁
    let hΓ₀ : 0 ≤ Γ η := ((interfaceOrbit_characterization β).2.1 (-η)).2.2.2.1.le
    let heq : ∀ t ∈ Ici L, p t ^ 2 = Γ t ^ 2 - (β : ℝ) := fun t ht =>
      sq_sqrt (momentum_bounds β.property.1 (hL.trans ht)
        (inward_gamma_linear_lower β t)).1.le
    let hΓ₁ : |derivWithin Γ (Ici L) η| ≤ 2 := by
      simpa only [Γ, reflected_first_jet hU.2.1 (uniqueDiffOn_Ici L η hη), abs_neg] using hb.2.2.1
    let hΓ₂ : η * |derivWithin (derivWithin Γ (Ici L)) (Ici L) η| ≤ 2 * G * A := by
      simpa only [Γ, reflected_second_jet hU.2.1 (uniqueDiffOn_Ici L) hη] using hb.2.2.2.1
    let hscale : η ≤ (2 / k) * p η := calc
      η = (k * η) / k := by field_simp
      _ ≤ (2 * p η) / k := div_le_div_of_nonneg_right (hb.1.trans (hp.2 η hη).2.1) hk.le
      _ = (2 / k) * p η := by ring
    let hp₁ : |derivWithin p (Ici L) η| ≤ 4 := by
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
        momentum_first_bound (hp.2 η hη).1 hΓ₀ (hp.2 η hη).2.1 zero_le_two hΓ₁
          (symbol_first_relation (uniqueDiffOn_Ici L) hp.1 hΓ heq hη)
    ⟨(hp.2 η hη).1, hscale, hp₁,
      by
        nlinarith only [momentum_second_bound (zero_le_one.trans hη₁)
          (hp.2 η hη).1 hΓ₀ (hp.2 η hη).2.1 hscale hΓ₁ hp₁ hΓ₂
          (symbol_second_relation (uniqueDiffOn_Ici L) hp.1 hΓ heq hη)],
      hb.2.2.2.2⟩

end GiantVortex.InterfaceWKB
end
