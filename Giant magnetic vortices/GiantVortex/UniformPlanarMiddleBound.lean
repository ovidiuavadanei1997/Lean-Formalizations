module

public import GiantVortex.PlanarEnergyIntegrability
public import GiantVortex.InterfaceCompactFamilies
public import GiantVortex.InterfaceParameterWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Ordinary compact-middle bound. A common source parameter window and
the proved arbitrary-interface quantitative estimate supply the constants.
No continuity in beta, compactness of a selected solution map, or additional
analytic bound is assumed. UNELABORATED. -/

public section

open Set

namespace GiantVortex.UniformPlanarDensity

open PlanarEnergyLocal PlanarEnergyIntegrability

theorem renorm_abs_le_of_nonnegative {a : ℝ} {f : ℝ → ℝ} {y : ℝ}
    (ha : 0 ≤ a) (hf : 0 ≤ f y) : |renorm a f y| ≤ f y + a := by
  dsimp only [renorm]
  by_cases hy : y ∈ Iio (0 : ℝ)
  · rw [indicator_of_mem hy]
    apply abs_le.mpr
    constructor <;> linarith only [ha, hf]
  · rw [indicator_of_notMem hy, sub_zero, abs_of_nonneg hf]
    exact le_add_of_nonneg_right ha

theorem compact_middle_renormalized_density_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ∈ J,
      let h := fun y : ℝ => densityH (β : ℝ) ((interfaceOrbit β).1 y)
        (deriv (interfaceOrbit β).1 y)
      let j := fun y : ℝ => densityJ (β : ℝ) ((interfaceOrbit β).1 y)
        ((interfaceOrbit β).2 y)
      let e := fun y : ℝ => densityE (β : ℝ) ((interfaceOrbit β).1 y)
        ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
        (deriv (interfaceOrbit β).2 y)
      ∀ y ∈ Icc (-1 : ℝ) 1,
        |renorm ((β : ℝ) / 2) h y| + |renorm ((β : ℝ) / 2) j y| +
          |renorm (β : ℝ) e y| ≤ B := by
  obtain ⟨b, a, hb, ha, hba, hLower⟩ :=
    InterfaceParameterWindow.exists_common_bounds J hJ
  let G : ℝ := 3 * a + 3
  let B : ℝ := (G + 2) ^ 2 + 3 * G ^ 2 + 16
  have hG : 0 < G := by dsimp only [G]; linarith only [ha]
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro β hβ
  dsimp only
  intro y hy
  have hbβ := hLower β (subset_closure hβ)
  have hquant := InterfaceCompactFamilies.quantitative_bounds hb hbβ ha hba
    (canonical_solution β) y
  have hyabs : |y| ≤ (1 : ℝ) := abs_le.mpr hy
  have hΓ : |(interfaceOrbit β).2 y| ≤ G := by
    dsimp only [G]
    linarith only [hquant.1, hyabs]
  have hp : |deriv (interfaceOrbit β).1 y| ≤ G + 2 := by
    linarith only [hquant.2.1, hΓ]
  have hΓsq : ((interfaceOrbit β).2 y) ^ 2 ≤ G ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) hG.le).mpr hΓ
  have hpsq : (deriv (interfaceOrbit β).1 y) ^ 2 ≤ (G + 2) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by linarith only [hG] : 0 ≤ G + 2)).mpr hp
  have hsign := (interfaceOrbit_characterization β).2.1 y
  have hφsq : ((interfaceOrbit β).1 y) ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      (sq_le_sq₀ hsign.1.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hsign.2.1.le
  have honesq : (1 - ((interfaceOrbit β).1 y) ^ 2) ^ 2 ≤ 1 := by
    have hn : 0 ≤ 1 - ((interfaceOrbit β).1 y) ^ 2 := by linarith only [hφsq]
    have hu : 1 - ((interfaceOrbit β).1 y) ^ 2 ≤ 1 := by
      nlinarith only [sq_nonneg ((interfaceOrbit β).1 y)]
    simpa only [one_pow] using (sq_le_sq₀ hn (by norm_num : (0 : ℝ) ≤ 1)).mpr hu
  have hΓφsq : ((interfaceOrbit β).2 y) ^ 2 *
      ((interfaceOrbit β).1 y) ^ 2 ≤ G ^ 2 := by
    have hm := mul_le_mul hΓsq hφsq
      (sq_nonneg ((interfaceOrbit β).1 y)) (sq_nonneg G)
    simpa only [mul_one] using hm
  have hpot : ((β : ℝ) / 2) * (1 - ((interfaceOrbit β).1 y) ^ 2) ^ 2 ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_left honesq
      (div_nonneg β.property.1.le (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith only [hm, β.property.2]
  have hH : densityH (β : ℝ) ((interfaceOrbit β).1 y)
      (deriv (interfaceOrbit β).1 y) ≤ (G + 2) ^ 2 + 2 := by
    dsimp only [densityH]
    linarith only [hpsq, hpot]
  have hJbound : densityJ (β : ℝ) ((interfaceOrbit β).1 y)
      ((interfaceOrbit β).2 y) ≤ G ^ 2 + 2 := by
    dsimp only [densityJ]
    linarith only [hΓφsq, hpot]
  have hH0 : 0 ≤ densityH (β : ℝ) ((interfaceOrbit β).1 y)
      (deriv (interfaceOrbit β).1 y) := by
    dsimp only [densityH]
    have hb0 := β.property.1.le
    positivity
  have hJ0 : 0 ≤ densityJ (β : ℝ) ((interfaceOrbit β).1 y)
      ((interfaceOrbit β).2 y) := by
    dsimp only [densityJ]
    have hb0 := β.property.1.le
    positivity
  have hE0 : 0 ≤ densityE (β : ℝ) ((interfaceOrbit β).1 y)
      ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
      (deriv (interfaceOrbit β).2 y) := by
    rw [canonical_energy_twice_j β y]
    exact mul_nonneg (by norm_num) hJ0
  have hρH := renorm_abs_le_of_nonnegative
    (f := fun z : ℝ => densityH (β : ℝ) ((interfaceOrbit β).1 z)
      (deriv (interfaceOrbit β).1 z)) (y := y)
    (div_nonneg β.property.1.le (by norm_num : (0 : ℝ) ≤ 2)) hH0
  have hρJ := renorm_abs_le_of_nonnegative
    (f := fun z : ℝ => densityJ (β : ℝ) ((interfaceOrbit β).1 z)
      ((interfaceOrbit β).2 z)) (y := y)
    (div_nonneg β.property.1.le (by norm_num : (0 : ℝ) ≤ 2)) hJ0
  have hρE := renorm_abs_le_of_nonnegative
    (f := fun z : ℝ => densityE (β : ℝ) ((interfaceOrbit β).1 z)
      ((interfaceOrbit β).2 z) (deriv (interfaceOrbit β).1 z)
      (deriv (interfaceOrbit β).2 z)) (y := y) β.property.1.le hE0
  rw [canonical_energy_twice_j β y] at hρE
  dsimp only [B]
  linarith only [hρH, hρJ, hρE, hH, hJbound, β.property.2]

end GiantVortex.UniformPlanarDensity

end
