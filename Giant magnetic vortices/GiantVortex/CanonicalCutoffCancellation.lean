module

public import GiantVortex.CutoffResidualBound
public import GiantVortex.UniformPlanarDensityMoments
public import GiantVortex.PlanarEnergySurface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory

namespace GiantVortex.CutoffCancellationOrdinary

open PlanarEnergyLocal PlanarEnergyIntegrability PlanarEnergySurface
open UniformPlanarDensity

theorem compact_interface_cutoff_cancellation
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ β ∈ J,
      let h := fun y : ℝ => densityH (β : ℝ) ((interfaceOrbit β).1 y)
        (deriv (interfaceOrbit β).1 y)
      let j := fun y : ℝ => densityJ (β : ℝ) ((interfaceOrbit β).1 y)
        ((interfaceOrbit β).2 y)
      let e := fun y : ℝ => densityE (β : ℝ) ((interfaceOrbit β).1 y)
        ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
        (deriv (interfaceOrbit β).2 y)
      let s := ∫ y : ℝ, renorm (β : ℝ) e y
      ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R → ∀ M : ℝ, 1 ≤ M →
        |((n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 4 * (R - M) ^ 2 +
            R * (∫ y : ℝ in Ioi (-M), h y) +
            (∫ y : ℝ in Ioi (-M), y * h y)) -
          ((n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 4 * R ^ 2 + s * R)| ≤
            B + B * R * Real.exp (-c * M ^ 2) ∧
        |(-2 * (n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 2 * (R - M) ^ 2 +
            2 * R * (∫ y : ℝ in Ioi (-M), j y) +
            2 * (∫ y : ℝ in Ioi (-M), y * j y)) -
          (-2 * (n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 2 * R ^ 2 + s * R)| ≤
            B + B * R * Real.exp (-c * M ^ 2) := by
  obtain ⟨c, C, hc, hC, hUniform⟩ :=
    compact_renormalized_density_moment_and_left_mass_bounds J hJ
  refine ⟨c, 2 * C, hc, by positivity, ?_⟩
  intro β hβ
  dsimp only
  intro n _hn R hR M hM
  let h := fun y : ℝ => densityH (β : ℝ) ((interfaceOrbit β).1 y)
    (deriv (interfaceOrbit β).1 y)
  let j := fun y : ℝ => densityJ (β : ℝ) ((interfaceOrbit β).1 y)
    ((interfaceOrbit β).2 y)
  let e := fun y : ℝ => densityE (β : ℝ) ((interfaceOrbit β).1 y)
    ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
    (deriv (interfaceOrbit β).2 y)
  let s : ℝ := ∫ y : ℝ, renorm (β : ℝ) e y
  let q := fun y : ℝ => |renorm ((β : ℝ) / 2) h y| +
    |renorm ((β : ℝ) / 2) j y| + |renorm (β : ℝ) e y|
  have hu : Integrable q ∧ Integrable (fun y : ℝ => |y| * q y) ∧
      (∫ y : ℝ, |y| * q y) ≤ C ∧
      ∀ L : ℝ, 1 ≤ L →
        (∫ y : ℝ in Iic (-L), q y) ≤ C * Real.exp (-c * L ^ 2) :=
    hUniform β hβ
  have hInts :
      (Integrable (renorm ((β : ℝ) / 2) h) ∧
        Integrable (fun y : ℝ => y * renorm ((β : ℝ) / 2) h y)) ∧
      (Integrable (renorm ((β : ℝ) / 2) j) ∧
        Integrable (fun y : ℝ => y * renorm ((β : ℝ) / 2) j y)) ∧
      (Integrable (renorm (β : ℝ) e) ∧
        Integrable (fun y : ℝ => y * renorm (β : ℝ) e y)) :=
    canonical_renormalized_integrability β
  have hMass : (∫ y : ℝ, renorm ((β : ℝ) / 2) h y) = s ∧
      2 * (∫ y : ℝ, renorm ((β : ℝ) / 2) j y) = s :=
    canonical_hj_renormalized_integrals β
  have hdH (y : ℝ) : |renorm ((β : ℝ) / 2) h y| ≤ q y := by
    dsimp only [q]
    linarith only [abs_nonneg (renorm ((β : ℝ) / 2) j y),
      abs_nonneg (renorm (β : ℝ) e y)]
  have hdJ (y : ℝ) : |renorm ((β : ℝ) / 2) j y| ≤ q y := by
    dsimp only [q]
    linarith only [abs_nonneg (renorm ((β : ℝ) / 2) h y),
      abs_nonneg (renorm (β : ℝ) e y)]
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hh := cutoff_residual_bound_of_dominating_density
    (a := (β : ℝ) / 2) (R := R) (M := M) (c := c) (C := C) (f := h) (q := q)
    hInts.1.1 hInts.1.2 hu.1 hu.2.1 hdH hu.2.2.1 (hu.2.2.2 M hM) hR.le hM0
  have hj := cutoff_residual_bound_of_dominating_density
    (a := (β : ℝ) / 2) (R := R) (M := M) (c := c) (C := C) (f := j) (q := q)
    hInts.2.1.1 hInts.2.1.2 hu.1 hu.2.1 hdJ hu.2.2.1 (hu.2.2.2 M hM) hR.le hM0
  have hHeq :
      (((n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 4 * (R - M) ^ 2 +
          R * (∫ y : ℝ in Ioi (-M), h y) +
          (∫ y : ℝ in Ioi (-M), y * h y)) -
        ((n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 4 * R ^ 2 + s * R)) =
      ((((β : ℝ) / 2) / 2 * (R - M) ^ 2 +
          R * (∫ y : ℝ in Ioi (-M), h y) +
          (∫ y : ℝ in Ioi (-M), y * h y)) -
        (((β : ℝ) / 2) / 2 * R ^ 2 +
          R * (∫ y : ℝ, renorm ((β : ℝ) / 2) h y))) := by
    rw [hMass.1]
    ring
  have hJeq :
      ((-2 * (n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 2 * (R - M) ^ 2 +
          2 * R * (∫ y : ℝ in Ioi (-M), j y) +
          2 * (∫ y : ℝ in Ioi (-M), y * j y)) -
        (-2 * (n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 2 * R ^ 2 + s * R)) =
      2 * ((((β : ℝ) / 2) / 2 * (R - M) ^ 2 +
          R * (∫ y : ℝ in Ioi (-M), j y) +
          (∫ y : ℝ in Ioi (-M), y * j y)) -
        (((β : ℝ) / 2) / 2 * R ^ 2 +
          R * (∫ y : ℝ, renorm ((β : ℝ) / 2) j y))) := by
    rw [← hMass.2]
    ring
  have hnonneg : 0 ≤ C + C * R * Real.exp (-c * M ^ 2) :=
    add_nonneg hC.le (mul_nonneg (mul_nonneg hC.le hR.le) (Real.exp_pos _).le)
  constructor
  · change |((n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 4 * (R - M) ^ 2 +
        R * (∫ y : ℝ in Ioi (-M), h y) +
        (∫ y : ℝ in Ioi (-M), y * h y)) -
      ((n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 4 * R ^ 2 + s * R)| ≤
        2 * C + (2 * C) * R * Real.exp (-c * M ^ 2)
    rw [hHeq]
    exact hh.trans (by nlinarith only [hnonneg])
  · change |(-2 * (n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 2 * (R - M) ^ 2 +
        2 * R * (∫ y : ℝ in Ioi (-M), j y) +
        2 * (∫ y : ℝ in Ioi (-M), y * j y)) -
      (-2 * (n : ℝ) ^ 2 / R ^ 2 + (β : ℝ) / 2 * R ^ 2 + s * R)| ≤
        2 * C + (2 * C) * R * Real.exp (-c * M ^ 2)
    rw [hJeq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hdoubled := mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [hdoubled]

end GiantVortex.CutoffCancellationOrdinary

end
