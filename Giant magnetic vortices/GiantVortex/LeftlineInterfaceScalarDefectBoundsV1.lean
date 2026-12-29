module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.InterfaceFirstOrderLeft
public import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common Gaussian bounds for both scalar interface potential defects.
The actual canonical interface supplies all tail estimates. No normalized
scalar model, amplitude lower bound, or family-continuity premise is used. -/

public section

open Set

namespace GiantVortex.LeftlineInterfaceScalarDefect

private theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 2)).2
  norm_num

/-- One positive rate and coefficient control both actual left remainders,
before every parameter in an arbitrary compactly contained set. -/
theorem exists_uniform_affine_left_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 < A ∧
      ∀ β ∈ J, ∀ y : ℝ, y ≤ -1 →
        |(interfaceOrbit β).1 y| +
          |(interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y| ≤
            A * Real.exp (-c * y ^ 2) := by
  obtain ⟨b, a, hb, ha, hba, hLower⟩ :=
    InterfaceParameterWindow.exists_common_bounds J hJ
  obtain ⟨A, hA, hBound⟩ :=
    InterfaceFirstOrderLeft.exists_uniform_first_order_left_bound hb ha hba
  refine ⟨Real.sqrt (b / 2) / 4, ?_, A, hA, ?_⟩
  · exact div_pos (Real.sqrt_pos.mpr (div_pos hb (by norm_num))) (by norm_num)
  · intro β hβ y hy
    have hU : InterfaceSolution β (interfaceOrbit β) :=
      ((interfaceOrbit_characterization β).1 _).mpr rfl
    have h := hBound β (hLower β (subset_closure hβ)) (interfaceOrbit β) hU y hy
    linarith only [h, abs_nonneg (deriv (interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ))]

private theorem scalar_defect_numeric_bound
    {β φ Γ y j A c : ℝ} (hβ : 0 ≤ β) (hβfour : β ≤ 4)
    (hA : 0 < A) (hc : 0 < c) (hj : |j| ≤ 3)
    (hTail : |φ| + |Γ + Real.sqrt β * y| ≤ A * Real.exp (-c * y ^ 2)) :
    |Γ ^ 2 - β * y ^ 2 + j * β * φ ^ 2| ≤
      (13 * A ^ 2 + 4 * A * |y|) * Real.exp (-c * y ^ 2) := by
  let g : ℝ := Γ + Real.sqrt β * y
  let E : ℝ := Real.exp (-c * y ^ 2)
  have hE : 0 < E := Real.exp_pos _
  have hEone : E ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg y)
  have hk : Real.sqrt β ≤ 2 := by
    calc
      Real.sqrt β ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt hβfour
      _ = 2 := sqrt_four
  have hφ : |φ| ≤ A * E := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hTail
  have hg : |g| ≤ A * E := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hTail
  have hAE : A * E ≤ A := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hEone hA.le)
  have hφA : |φ| ≤ A := hφ.trans hAE
  have hgA : |g| ≤ A := hg.trans hAE
  have hφsq : φ ^ 2 ≤ A ^ 2 * E := by
    calc
      φ ^ 2 = |φ| * |φ| := by rw [← sq_abs]; ring
      _ ≤ (A * E) * A := mul_le_mul hφ hφA (abs_nonneg _) (mul_nonneg hA.le hE.le)
      _ = A ^ 2 * E := by ring
  have hgsq : g ^ 2 ≤ A ^ 2 * E := by
    calc
      g ^ 2 = |g| * |g| := by rw [← sq_abs]; ring
      _ ≤ (A * E) * A := mul_le_mul hg hgA (abs_nonneg _) (mul_nonneg hA.le hE.le)
      _ = A ^ 2 * E := by ring
  have hCross : 2 * Real.sqrt β * |y| * |g| ≤ 4 * A * |y| * E := by
    calc
      2 * Real.sqrt β * |y| * |g| ≤ (2 * 2 * |y|) * (A * E) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk (by norm_num)) (abs_nonneg _))
          hg (abs_nonneg _) (by positivity)
      _ = 4 * A * |y| * E := by ring
  have hCoefficient : |j| * β ≤ 12 := by
    have h := mul_le_mul hj hβfour hβ (by norm_num : (0 : ℝ) ≤ 3)
    norm_num at h
    exact h
  have hCubic : |j| * β * φ ^ 2 ≤ 12 * A ^ 2 * E := by
    calc
      |j| * β * φ ^ 2 ≤ 12 * (A ^ 2 * E) :=
        mul_le_mul hCoefficient hφsq (sq_nonneg _) (by norm_num)
      _ = 12 * A ^ 2 * E := by ring
  have hIdentity : Γ ^ 2 - β * y ^ 2 + j * β * φ ^ 2 =
      g ^ 2 - 2 * Real.sqrt β * y * g + j * β * φ ^ 2 := by
    calc
      Γ ^ 2 - β * y ^ 2 + j * β * φ ^ 2 =
          Γ ^ 2 - Real.sqrt β ^ 2 * y ^ 2 + j * β * φ ^ 2 := by
            rw [Real.sq_sqrt hβ]
      _ = g ^ 2 - 2 * Real.sqrt β * y * g + j * β * φ ^ 2 := by
        dsimp only [g]
        ring
  rw [hIdentity]
  calc
    |g ^ 2 - 2 * Real.sqrt β * y * g + j * β * φ ^ 2| ≤
        |g ^ 2| + |2 * Real.sqrt β * y * g| + |j * β * φ ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ = g ^ 2 + 2 * Real.sqrt β * |y| * |g| + |j| * β * φ ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg g), abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.sqrt_nonneg β), abs_mul, abs_mul,
        abs_of_nonneg hβ, abs_of_nonneg (sq_nonneg φ)]
    _ ≤ A ^ 2 * E + 4 * A * |y| * E + 12 * A ^ 2 * E :=
      add_le_add (add_le_add hgsq hCross) hCubic
    _ = (13 * A ^ 2 + 4 * A * |y|) * Real.exp (-c * y ^ 2) := by
      dsimp only [E]
      ring

/-- Both source scalar defects have one common Gaussian envelope. The
transparent auxiliary coefficient range includes the two source values1,3. -/
theorem exists_uniform_scalar_defect_gaussian_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ β ∈ J, ∀ j : ℝ, |j| ≤ 3 → ∀ y : ℝ, y ≤ -1 →
        |(interfaceOrbit β).2 y ^ 2 - (β : ℝ) * y ^ 2 +
          j * (β : ℝ) * (interfaceOrbit β).1 y ^ 2| ≤ C * Real.exp (-c * y ^ 2) := by
  obtain ⟨c₀, hc₀, A, hA, hTail⟩ := exists_uniform_affine_left_bound J hJ
  have hCoeff : 0 < 13 * A ^ 2 + 4 * A := by positivity
  obtain ⟨C, hC, hAbsorb⟩ :=
    GaussianPolynomialAbsorption.exists_slower_gaussian_bound 1 hCoeff (half_lt_self hc₀)
  refine ⟨c₀ / 2, half_pos hc₀, C, hC, ?_⟩
  intro β hβ j hj y hy
  have hNumeric := scalar_defect_numeric_bound β.property.1.le β.property.2.le
    hA hc₀ hj (hTail β hβ y hy)
  have hBracketOne : 1 ≤ Real.sqrt (1 + y ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg y])
  have hBracketAbs : |y| ≤ Real.sqrt (1 + y ^ 2) :=
    Real.abs_le_sqrt (by linarith)
  have hPolynomial : 13 * A ^ 2 + 4 * A * |y| ≤
      (13 * A ^ 2 + 4 * A) * Real.sqrt (1 + y ^ 2) := by
    have hOne := mul_le_mul_of_nonneg_left hBracketOne
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13) (sq_nonneg A))
    have hAbs := mul_le_mul_of_nonneg_left hBracketAbs
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA.le)
    nlinarith only [hOne, hAbs]
  exact hNumeric.trans ((mul_le_mul_of_nonneg_right hPolynomial (Real.exp_pos _).le).trans
    (by simpa only [pow_one] using hAbsorb y))

/-- The distinct j1 and j3 defects share the same constants. -/
theorem exists_uniform_two_scalar_defect_gaussian_bounds
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J, ∀ y : ℝ, y ≤ -1 →
      (|(interfaceOrbit β).2 y ^ 2 - (β : ℝ) * y ^ 2 +
          (β : ℝ) * (interfaceOrbit β).1 y ^ 2| ≤ C * Real.exp (-c * y ^ 2)) ∧
      (|(interfaceOrbit β).2 y ^ 2 - (β : ℝ) * y ^ 2 +
          3 * (β : ℝ) * (interfaceOrbit β).1 y ^ 2| ≤ C * Real.exp (-c * y ^ 2)) := by
  obtain ⟨c, hc, C, hC, hBound⟩ := exists_uniform_scalar_defect_gaussian_bound J hJ
  refine ⟨c, hc, C, hC, ?_⟩
  intro β hβ y hy
  constructor
  · simpa only [one_mul] using hBound β hβ 1 (by norm_num) y hy
  · exact hBound β hβ 3 (by norm_num) y hy

/-- The literal source-scaled j1/j3 perturbations have a common Gaussian
envelope on one fixed x-ray. The inverse-square derivative factor is explicit. -/
theorem exists_uniform_rescaled_scalar_defect_gaussian_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ d : ℝ, 0 < d ∧ ∃ Q : ℝ, 0 < Q ∧
      ∀ β ∈ J, ∀ j : ℝ, |j| ≤ 3 → ∀ x : ℝ, x ≤ -2 →
        |(2 * Real.sqrt (β : ℝ))⁻¹ *
          ((interfaceOrbit β).2 (x / Real.sqrt (2 * Real.sqrt (β : ℝ))) ^ 2 -
            (β : ℝ) * (x / Real.sqrt (2 * Real.sqrt (β : ℝ))) ^ 2 +
              j * (β : ℝ) *
                (interfaceOrbit β).1 (x / Real.sqrt (2 * Real.sqrt (β : ℝ))) ^ 2)| ≤
          Q * Real.exp (-d * x ^ 2) := by
  obtain ⟨c, hc, C, hC, hDefect⟩ := exists_uniform_scalar_defect_gaussian_bound J hJ
  obtain ⟨b, a, hb, _ha, _hba, hLower⟩ := InterfaceParameterWindow.exists_common_bounds J hJ
  let L : ℝ := 2 * Real.sqrt b
  have hL : 0 < L := mul_pos (by norm_num) (Real.sqrt_pos.mpr hb)
  refine ⟨c / 4, div_pos hc (by norm_num), C / L, div_pos hC hL, ?_⟩
  intro β hβ j hj x hx
  let K : ℝ := 2 * Real.sqrt (β : ℝ)
  let lam : ℝ := Real.sqrt K
  have hK : 0 < K := mul_pos (by norm_num) (Real.sqrt_pos.mpr β.property.1)
  have hLam : 0 < lam := Real.sqrt_pos.mpr hK
  have hLamsq : lam ^ 2 = K := Real.sq_sqrt hK.le
  have hKfour : K ≤ 4 := by
    have hk : Real.sqrt (β : ℝ) ≤ 2 := by
      calc
        Real.sqrt (β : ℝ) ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt β.property.2.le
        _ = 2 := sqrt_four
    dsimp only [K]
    linarith only [hk]
  have hLamtwo : lam ≤ 2 := by
    calc
      lam ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt hKfour
      _ = 2 := sqrt_four
  have hy : x / lam ≤ -1 := by
    apply (div_le_iff₀ hLam).2
    linarith only [hx, hLamtwo]
  have hLK : L ≤ K := by
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hLower β (subset_closure hβ))) (by norm_num)
  have hInv : K⁻¹ ≤ L⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hL hLK
  have hQuotient : (x / lam) ^ 2 * K = x ^ 2 := by
    rw [div_pow, hLamsq]
    exact div_mul_cancel₀ _ hK.ne'
  have hSquare : x ^ 2 / 4 ≤ (x / lam) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hKfour (sq_nonneg (x / lam))
    nlinarith only [h, hQuotient]
  have hExp : Real.exp (-c * (x / lam) ^ 2) ≤ Real.exp (-(c / 4) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hSquare hc.le
    nlinarith only [h]
  have hR := hDefect β hβ j hj (x / lam) hy
  change |K⁻¹ *
    ((interfaceOrbit β).2 (x / lam) ^ 2 - (β : ℝ) * (x / lam) ^ 2 +
      j * (β : ℝ) * (interfaceOrbit β).1 (x / lam) ^ 2)| ≤
        (C / L) * Real.exp (-(c / 4) * x ^ 2)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hK)]
  calc
    K⁻¹ * |(interfaceOrbit β).2 (x / lam) ^ 2 - (β : ℝ) * (x / lam) ^ 2 +
        j * (β : ℝ) * (interfaceOrbit β).1 (x / lam) ^ 2| ≤
        K⁻¹ * (C * Real.exp (-c * (x / lam) ^ 2)) :=
      mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hK.le)
    _ ≤ L⁻¹ * (C * Real.exp (-(c / 4) * x ^ 2)) :=
      mul_le_mul hInv (mul_le_mul_of_nonneg_left hExp hC.le)
        (mul_nonneg hC.le (Real.exp_pos _).le) (inv_nonneg.mpr hL.le)
    _ = (C / L) * Real.exp (-(c / 4) * x ^ 2) := by
      rw [div_eq_mul_inv]
      ring

end GiantVortex.LeftlineInterfaceScalarDefect

end
