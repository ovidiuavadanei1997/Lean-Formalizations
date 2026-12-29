module

public import GiantVortex.RadialUniformLeftData
public import GiantVortex.RadialLocalC2Bounds
public import GiantVortex.RadialTranslatedEquations
import Mathlib.Tactic.Linarith

/-! Actual-minimizer uniform C² bounds on every fixed translated window. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem exists_uniform_translated_c2_bounds (b : ℝ) (hb : 0 < b) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ 4 →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        let φ := fun y => U.1 (R + y)
        let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        2 ≤ R ∧ 2 * M ≤ R ∧ ContDiffOn ℝ 2 φ (Icc (-M) M) ∧
          ContDiffOn ℝ 2 Γ (Icc (-M) M) ∧
          ∀ y ∈ Icc (-M) M,
            |φ y| ≤ C ∧ |Γ y| ≤ C ∧ |deriv φ y| ≤ C ∧ |deriv Γ y| ≤ C ∧
              |deriv (deriv φ) y| ≤ C ∧ |deriv (deriv Γ) y| ≤ C := by
  obtain ⟨L0, hL0, hleft⟩ := exists_uniform_magnetic_left_data b hb
  let L : ℝ := max L0 (M + 2)
  have hL0L : L0 ≤ L := le_max_left _ _
  have hML : M + 1 ≤ L := (by linarith : M + 1 ≤ M + 2).trans (le_max_right _ _)
  have hL1 : 1 ≤ L := by linarith only [hML, hM]
  obtain ⟨B, hB, N, hN, hdata⟩ := hleft L hL0L
  obtain ⟨C, hC, hlocal⟩ := exists_local_c2_bound M L B hM hML hB
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn β hβb hβ4 U hU hmin R hR hE
  have hβ : 0 < β := hb.trans_le hβb
  obtain ⟨hRL, hvalue, hderiv⟩ := hdata n hn β hβb hβ4 U hU hmin R hR hE
  have hR2 : 2 ≤ R := by linarith only [hRL, hL1]
  have hRM : 2 * M ≤ R := by linarith only [hRL, hML]
  have hpositive : ∀ y ∈ Icc (-L) M, 0 < R + y := by
    intro y hy
    linarith only [hRL, hL1, hy.1]
  obtain ⟨hφ, ha, heq⟩ := RadialVariation.classical_equations_of_minimum (by omega : 1 ≤ n) hU hmin
  let φ : ℝ → ℝ := fun y => U.1 (R + y)
  let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
  have hφC : ∀ y ∈ Icc (-L) M, ContDiffAt ℝ 2 φ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpositive y hy)
  have hΓC : ∀ y ∈ Icc (-L) M, ContDiffAt ℝ 2 Γ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpositive y hy)
  have hcap : ∀ y ∈ Icc (-L) M, 0 ≤ φ y ∧ φ y ≤ 1 :=
    fun y hy => ⟨(hU.2.2.2.1 (R + y) (hpositive y hy)).1,
      RadialCap.scalar_le_one_of_minimum hβ hU hmin (R + y) (hpositive y hy)⟩
  have hφeq : ∀ y ∈ Icc (-L) M, deriv (deriv φ) y + (R + y)⁻¹ * deriv φ y =
      Γ y ^ 2 * φ y + β * φ y * (φ y ^ 2 - 1) :=
    fun y hy => RadialTranslationCalculus.translated_scalar_equation hφ (hpositive y hy)
      (heq (R + y) (hpositive y hy)).1
  have hΓeq : ∀ y ∈ Icc (-L) M, deriv (deriv Γ) y + (R + y)⁻¹ * deriv Γ y -
      ((R + y)⁻¹) ^ 2 * Γ y = 2 * Γ y * φ y ^ 2 :=
    fun y hy => RadialTranslationCalculus.translated_gauge_equation ha (hpositive y hy)
      (heq (R + y) (hpositive y hy)).2
  have hinit : max |Γ (-L)| |deriv Γ (-L)| ≤ B :=
    max_le (by simpa only [Γ, ← sub_eq_add_neg] using hvalue) hderiv
  have hbounds := hlocal R hRL β hβ.le hβ4 φ Γ hφC hΓC hcap hφeq hΓeq hinit
  have hsub : Icc (-M) M ⊆ Icc (-L) M := Icc_subset_Icc (by linarith only [hML]) le_rfl
  exact ⟨hR2, hRM, (fun y hy => (hφC y (hsub hy)).contDiffWithinAt),
    (fun y hy => (hΓC y (hsub hy)).contDiffWithinAt), hbounds⟩

end GiantVortex.RadialCore
end
