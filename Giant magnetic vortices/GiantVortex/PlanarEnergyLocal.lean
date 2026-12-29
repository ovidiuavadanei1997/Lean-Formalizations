module

public import GiantVortex.Frozen.InterfaceUniformTailsV1
public import GiantVortex.GaussianPolynomialAbsorption
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace GiantVortex.PlanarEnergyLocal

/-- A polynomial in five real numbers; its arguments remain explicit. -/
@[expose] noncomputable def densityE (b f g p q : ℝ) : ℝ :=
  p ^ 2 + (1 / 2 : ℝ) * q ^ 2 + g ^ 2 * f ^ 2 +
    (b / 2) * (1 - f ^ 2) ^ 2

/-- A polynomial in three real numbers. -/
@[expose] noncomputable def densityH (b f p : ℝ) : ℝ :=
  p ^ 2 + (b / 2) * (1 - f ^ 2) ^ 2

/-- A polynomial in three real numbers. -/
@[expose] noncomputable def densityJ (b f g : ℝ) : ℝ :=
  g ^ 2 * f ^ 2 + (b / 2) * (1 - f ^ 2) ^ 2

theorem energy_twice_j_of_hamiltonian (b f g p q : ℝ)
    (h : p ^ 2 + (1 / 2 : ℝ) * q ^ 2 = densityJ b f g) :
    densityE b f g p q = 2 * densityJ b f g := by
  dsimp only [densityE, densityJ] at *
  linarith only [h]

theorem h_left_polynomial (b f p : ℝ) :
    densityH b f p - b / 2 =
      p ^ 2 - b * f ^ 2 + (b / 2) * f ^ 4 := by
  dsimp only [densityH]
  ring

theorem j_left_polynomial (b f g p q : ℝ) (hb : 0 ≤ b)
    (h : p ^ 2 + (1 / 2 : ℝ) * q ^ 2 = densityJ b f g) :
    densityJ b f g - b / 2 =
      p ^ 2 - Real.sqrt b * (q + Real.sqrt b) +
        (1 / 2 : ℝ) * (q + Real.sqrt b) ^ 2 := by
  rw [← h]
  nlinarith only [Real.sq_sqrt hb]

theorem canonical_solution (β : Set.Ioo (0 : ℝ) 4) :
    InterfaceSolution β (interfaceOrbit β) :=
  ((interfaceOrbit_characterization β).1 (interfaceOrbit β)).mpr rfl

theorem canonical_j_hamiltonian (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) :
    densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y) =
      (deriv (interfaceOrbit β).1 y) ^ 2 +
        (1 / 2 : ℝ) * (deriv (interfaceOrbit β).2 y) ^ 2 := by
  exact ((interfaceOrbit_characterization β).2.2 y).symm

theorem canonical_energy_twice_j (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) :
    densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
      (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y) =
      2 * densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y) :=
  energy_twice_j_of_hamiltonian _ _ _ _ _
    ((interfaceOrbit_characterization β).2.2 y)

theorem canonical_affine_derivative (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) :
    deriv (fun t : ℝ => (interfaceOrbit β).2 t +
      Real.sqrt (β : ℝ) * t) y =
      deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ) := by
  have hd := ((canonical_solution β).2.1.differentiable (by norm_num) y).hasDerivAt
  simpa only [Pi.add_def, id_eq, mul_one] using
    (HasDerivAt.add hd ((hasDerivAt_id y).const_mul (Real.sqrt (β : ℝ)))).deriv

theorem canonical_magnetic_product_hasDerivAt
    (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ => (interfaceOrbit β).2 t * deriv (interfaceOrbit β).2 t)
      ((deriv (interfaceOrbit β).2 y) ^ 2 +
        2 * (interfaceOrbit β).2 y ^ 2 * (interfaceOrbit β).1 y ^ 2) y := by
  have hΓ := (canonical_solution β).2.1
  have hfirst := (hΓ.differentiable (by norm_num) y).hasDerivAt
  have hsecond := (hΓ.differentiable_deriv_two y).hasDerivAt
  have hode := (canonical_solution β).2.2.2.1 y
  convert hfirst.mul hsecond using 1
  rw [hode]
  ring

theorem canonical_h_energy_derivative
    (β : Set.Ioo (0 : ℝ) 4) (y : ℝ) :
    densityH (β : ℝ) ((interfaceOrbit β).1 y) (deriv (interfaceOrbit β).1 y) =
      densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
        (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y) -
      (1 / 2 : ℝ) * deriv
        (fun t : ℝ => (interfaceOrbit β).2 t * deriv (interfaceOrbit β).2 t) y := by
  rw [(canonical_magnetic_product_hasDerivAt β y).deriv]
  dsimp only [densityH, densityE]
  ring

theorem canonical_densities_continuous (β : Set.Ioo (0 : ℝ) 4) :
    Continuous (fun y : ℝ =>
      densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
        (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)) ∧
    Continuous (fun y : ℝ =>
      densityH (β : ℝ) ((interfaceOrbit β).1 y) (deriv (interfaceOrbit β).1 y)) ∧
    Continuous (fun y : ℝ =>
      densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)) := by
  have hΦ := (canonical_solution β).1
  have hΓ := (canonical_solution β).2.1
  have hf := hΦ.continuous
  have hg := hΓ.continuous
  have hp := hΦ.continuous_deriv (by norm_num)
  have hq := hΓ.continuous_deriv (by norm_num)
  dsimp only [densityE, densityH, densityJ]
  refine ⟨?_, ?_, ?_⟩
  · exact (((hp.pow 2).add (continuous_const.mul (hq.pow 2))).add
      ((hg.pow 2).mul (hf.pow 2))).add
      (continuous_const.mul ((continuous_const.sub (hf.pow 2)).pow 2))
  · exact (hp.pow 2).add
      (continuous_const.mul ((continuous_const.sub (hf.pow 2)).pow 2))
  · exact ((hg.pow 2).mul (hf.pow 2)).add
      (continuous_const.mul ((continuous_const.sub (hf.pow 2)).pow 2))

theorem canonical_left_base_envelope (β : Set.Ioo (0 : ℝ) 4) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ y : ℝ, y ≤ -1 →
      |(interfaceOrbit β).1 y| + |deriv (interfaceOrbit β).1 y| +
        |(interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y| +
        |deriv (fun t : ℝ => (interfaceOrbit β).2 t +
            Real.sqrt (β : ℝ) * t) y| ≤ A * Real.exp (-c * y ^ 2) := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  have hcompact : IsCompact (closure ({β} : Set (Set.Ioo (0 : ℝ) 4))) := by
    simpa only [isClosed_singleton.closure_eq] using
      (isCompact_singleton : IsCompact ({β} : Set (Set.Ioo (0 : ℝ) 4)))
  obtain ⟨c, hc, horders, _hcontinuity⟩ := hN {β} hcompact
  obtain ⟨A0, hA0, hzero⟩ := horders 0
  obtain ⟨A1, hA1, hone⟩ := horders 1
  obtain ⟨B0, hB0, hBzero⟩ :=
    GaussianPolynomialAbsorption.exists_slower_gaussian_bound (N 0)
      (A := A0) (c := c) (d := c / 2) hA0 (by linarith)
  obtain ⟨B1, hB1, hBone⟩ :=
    GaussianPolynomialAbsorption.exists_slower_gaussian_bound (N 1)
      (A := A1) (c := c) (d := c / 2) hA1 (by linarith)
  refine ⟨c / 2, B0 + B1, by linarith, by linarith, ?_⟩
  intro y hy
  have h0 := ((hzero β (by simp)).1 y hy).trans (hBzero y)
  have h1 := ((hone β (by simp)).1 y hy).trans (hBone y)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  linarith only [h0, h1]

theorem canonical_right_base_envelope (β : Set.Ioo (0 : ℝ) 4) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ y : ℝ, 1 ≤ y →
      |1 - (interfaceOrbit β).1 y| + |(interfaceOrbit β).2 y| +
        |deriv (interfaceOrbit β).1 y| + |deriv (interfaceOrbit β).2 y| ≤
      A * Real.exp (-c * y) := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  have hcompact : IsCompact (closure ({β} : Set (Set.Ioo (0 : ℝ) 4))) := by
    simpa only [isClosed_singleton.closure_eq] using
      (isCompact_singleton : IsCompact ({β} : Set (Set.Ioo (0 : ℝ) 4)))
  obtain ⟨c, hc, horders, _hcontinuity⟩ := hN {β} hcompact
  obtain ⟨A0, hA0, hzero⟩ := horders 0
  obtain ⟨A1, hA1, hone⟩ := horders 1
  refine ⟨c, A0 + A1, hc, by linarith, ?_⟩
  intro y hy
  have h0 := (hzero β (by simp)).2 y hy
  have h1 := (hone β (by simp)).2 y hy
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  have hΦd := ((canonical_solution β).1.differentiable (by norm_num) y).hasDerivAt
  have hOneSub : HasDerivAt
      (fun t : ℝ => 1 - (interfaceOrbit β).1 t)
      (-deriv (interfaceOrbit β).1 y) y :=
    HasDerivAt.const_sub (1 : ℝ) hΦd
  rw [hOneSub.deriv, abs_neg] at h1
  linarith only [h0, h1]

end GiantVortex.PlanarEnergyLocal

end

