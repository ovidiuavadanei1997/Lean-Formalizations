module

public import GiantVortex.PlanarEnergyLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Ordinary compact-parameter envelope proposal. The rate and coefficient
are chosen before the parameter and both tails. No parameter-continuity
estimate or additional analytic hypothesis is assumed. UNELABORATED. -/

public section

open Set

namespace GiantVortex.UniformPlanarDensity

open PlanarEnergyLocal

theorem compact_base_envelopes (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ β ∈ J,
      (∀ y : ℝ, y ≤ -1 →
        |(interfaceOrbit β).1 y| + |deriv (interfaceOrbit β).1 y| +
          |(interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y| +
          |deriv (fun t : ℝ => (interfaceOrbit β).2 t +
              Real.sqrt (β : ℝ) * t) y| ≤ A * Real.exp (-c * y ^ 2)) ∧
      (∀ y : ℝ, 1 ≤ y →
        |1 - (interfaceOrbit β).1 y| + |(interfaceOrbit β).2 y| +
          |deriv (interfaceOrbit β).1 y| + |deriv (interfaceOrbit β).2 y| ≤
            A * Real.exp (-c * y)) := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  obtain ⟨c, hc, horders, _hcontinuity⟩ := hN J hJ
  obtain ⟨A0, hA0, hzero⟩ := horders 0
  obtain ⟨A1, hA1, hone⟩ := horders 1
  obtain ⟨B0, hB0, hBzero⟩ :=
    GaussianPolynomialAbsorption.exists_slower_gaussian_bound (N 0)
      (A := A0) (c := c) (d := c / 2) hA0 (by linarith)
  obtain ⟨B1, hB1, hBone⟩ :=
    GaussianPolynomialAbsorption.exists_slower_gaussian_bound (N 1)
      (A := A1) (c := c) (d := c / 2) hA1 (by linarith)
  let A : ℝ := B0 + B1 + A0 + A1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hBL : B0 + B1 ≤ A := by dsimp only [A]; linarith only [hA0, hA1]
  have hBR : A0 + A1 ≤ A := by dsimp only [A]; linarith only [hB0, hB1]
  refine ⟨c / 2, A, by linarith only [hc], hA, ?_⟩
  intro β hβ
  constructor
  · intro y hy
    have h0 := ((hzero β hβ).1 y hy).trans (hBzero y)
    have h1 := ((hone β hβ).1 y hy).trans (hBone y)
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
    have hcoeff := mul_le_mul_of_nonneg_right hBL
      (Real.exp_pos (-(c / 2) * y ^ 2)).le
    linarith only [h0, h1, hcoeff]
  · intro y hy
    have h0 := (hzero β hβ).2 y hy
    have h1 := (hone β hβ).2 y hy
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
    have hΦd := ((canonical_solution β).1.differentiable (by norm_num) y).hasDerivAt
    have hOneSub : HasDerivAt
        (fun t : ℝ => 1 - (interfaceOrbit β).1 t)
        (-deriv (interfaceOrbit β).1 y) y :=
      by simpa using (hΦd.hasFDerivAt.const_sub (1 : ℝ)).hasDerivAt
    rw [hOneSub.deriv, abs_neg] at h1
    have hpoint :
        |1 - (interfaceOrbit β).1 y| + |(interfaceOrbit β).2 y| +
          |deriv (interfaceOrbit β).1 y| + |deriv (interfaceOrbit β).2 y| ≤
          (A0 + A1) * Real.exp (-c * y) := by
      linarith only [h0, h1]
    have hy0 : 0 ≤ y := le_trans (by norm_num) hy
    have hgap : 0 ≤ (c - c / 2) * y :=
      mul_nonneg (by linarith only [hc]) hy0
    have hexp : Real.exp (-c * y) ≤ Real.exp (-(c / 2) * y) :=
      Real.exp_le_exp.mpr (by nlinarith only [hgap])
    exact hpoint.trans ((mul_le_mul_of_nonneg_right hBR (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp hA.le))

end GiantVortex.UniformPlanarDensity

end
