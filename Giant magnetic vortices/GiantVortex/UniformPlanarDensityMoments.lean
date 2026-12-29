module

public import GiantVortex.UniformPlanarDensityEnvelopes
public import GiantVortex.UniformPlanarMiddleBound
public import GiantVortex.CommonEnvelopeIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual three renormalized canonical densities have one common full
absolute first-moment bound and one common negative Gaussian mass bound.
Both witnesses precede beta and the truncation. Every conditional ordinary
integration input is produced inside this proof. UNELABORATED. -/

public section

open Set MeasureTheory

namespace GiantVortex.UniformPlanarDensity

open PlanarEnergyLocal PlanarEnergyIntegrability

theorem compact_renormalized_density_moment_and_left_mass_bounds
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    let q := fun (β : Ioo (0 : ℝ) 4) (y : ℝ) =>
      |renorm ((β : ℝ) / 2)
        (fun z : ℝ => densityH (β : ℝ) ((interfaceOrbit β).1 z)
          (deriv (interfaceOrbit β).1 z)) y| +
      |renorm ((β : ℝ) / 2)
        (fun z : ℝ => densityJ (β : ℝ) ((interfaceOrbit β).1 z)
          ((interfaceOrbit β).2 z)) y| +
      |renorm (β : ℝ)
        (fun z : ℝ => densityE (β : ℝ) ((interfaceOrbit β).1 z)
          ((interfaceOrbit β).2 z) (deriv (interfaceOrbit β).1 z)
          (deriv (interfaceOrbit β).2 z)) y|
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β ∈ J,
      Integrable (q β) ∧ Integrable (fun y : ℝ => |y| * q β y) ∧
      (∫ y : ℝ, |y| * q β y) ≤ C ∧
      ∀ M : ℝ, 1 ≤ M →
        (∫ y : ℝ in Iic (-M), q β y) ≤ C * Real.exp (-c * M ^ 2) := by
  let q := fun (β : Ioo (0 : ℝ) 4) (y : ℝ) =>
    |renorm ((β : ℝ) / 2)
      (fun z : ℝ => densityH (β : ℝ) ((interfaceOrbit β).1 z)
        (deriv (interfaceOrbit β).1 z)) y| +
    |renorm ((β : ℝ) / 2)
      (fun z : ℝ => densityJ (β : ℝ) ((interfaceOrbit β).1 z)
        ((interfaceOrbit β).2 z)) y| +
    |renorm (β : ℝ)
      (fun z : ℝ => densityE (β : ℝ) ((interfaceOrbit β).1 z)
        ((interfaceOrbit β).2 z) (deriv (interfaceOrbit β).1 z)
        (deriv (interfaceOrbit β).2 z)) y|
  change ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β ∈ J,
    Integrable (q β) ∧ Integrable (fun y : ℝ => |y| * q β y) ∧
    (∫ y : ℝ, |y| * q β y) ≤ C ∧
    ∀ M : ℝ, 1 ≤ M →
      (∫ y : ℝ in Iic (-M), q β y) ≤ C * Real.exp (-c * M ^ 2)
  obtain ⟨c, Bt, hc, hBt, hTail⟩ := compact_density_envelopes J hJ
  obtain ⟨Bm, hBm, hMid⟩ := compact_middle_renormalized_density_bound J hJ
  let B : ℝ := Bt + Bm
  have hB : 0 < B := add_pos hBt hBm
  have hBtB : Bt ≤ B := le_add_of_nonneg_right hBm.le
  have hBmB : Bm ≤ B := le_add_of_nonneg_left hBt.le
  obtain ⟨C1, hC1, hMoment⟩ := exists_common_first_moment_bound hc hB.le
  obtain ⟨C2, hC2, hMass⟩ := exists_common_gaussian_left_mass_bound hc hB.le
  refine ⟨c / 2, C1 + C2, half_pos hc, add_pos hC1 hC2, ?_⟩
  intro β hβ
  have hInts := canonical_renormalized_integrability β
  have hq : Integrable (q β) :=
    (hInts.1.1.abs.add hInts.2.1.1.abs).add hInts.2.2.1.abs
  have hqm : Integrable (fun y : ℝ => |y| * q β y) := by
    convert (hInts.1.2.norm.add hInts.2.1.2.norm).add hInts.2.2.2.norm using 1
    funext y
    simp only [q, Real.norm_eq_abs, abs_mul, Pi.add_apply]
    ring
  have hleft : ∀ y : ℝ, y ≤ -1 → q β y ≤ B * Real.exp (-c * y ^ 2) := by
    intro y hy
    have hy0 : y ∈ Iio (0 : ℝ) := by change y < 0; linarith only [hy]
    have hcoeff := mul_le_mul_of_nonneg_right hBtB (Real.exp_pos (-c * y ^ 2)).le
    simpa only [q, renorm, indicator_of_mem hy0] using
      ((hTail β hβ).1 y hy).trans hcoeff
  have hmiddle : ∀ y ∈ Icc (-1 : ℝ) 1, q β y ≤ B := by
    intro y hy
    have hmid := hMid β hβ y hy
    exact hmid.trans hBmB
  have hright : ∀ y : ℝ, 1 ≤ y → q β y ≤ B * Real.exp (-c * y) := by
    intro y hy
    have hy0 : y ∉ Iio (0 : ℝ) := by
      show ¬ y < 0
      exact not_lt_of_ge (le_trans (by norm_num) hy)
    have hcoeff := mul_le_mul_of_nonneg_right hBtB (Real.exp_pos (-c * y)).le
    simpa only [q, renorm, indicator_of_notMem hy0, sub_zero] using
      ((hTail β hβ).2 y hy).trans hcoeff
  have hmoment := hMoment (q β) hqm hleft hmiddle hright
  refine ⟨hq, hqm, hmoment.trans (le_add_of_nonneg_right hC2.le), ?_⟩
  intro M hM
  exact (hMass (q β) hq hleft M hM).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1.le) (Real.exp_pos _).le)

end GiantVortex.UniformPlanarDensity

end
