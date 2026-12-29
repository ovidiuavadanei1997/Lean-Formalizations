module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.InterfaceFirstOrderLeft
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.PrivateGaussianMomentsBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Source magnetic coefficient comparisons. The actual canonical interface
produces the gauge estimate. The scalar profile comparisons and the actual
positive amplitude identity are transparent intermediate inputs; this file
does not claim to produce those profiles or identify the physical amplitude. -/

public section

open Set Real

namespace GiantVortex.LeftlineSourceMagneticComparisonsV1

open PrivateGaussianMoments

/-- A compact parameter closure supplies one positive lower frequency and
one pair of linear gauge bounds, before every parameter and left coordinate.
No nonemptiness, connectedness or quotient asymptotic is required. -/
theorem exists_uniform_gauge_linear_bounds
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) (R : ℝ) :
    ∃ klo cΓ CΓ Y : ℝ, 0 < klo ∧ 0 < cΓ ∧ 0 < CΓ ∧
      R ≤ Y ∧ 1 ≤ Y ∧ ∀ β ∈ J, klo ≤ Real.sqrt (β : ℝ) ∧
        Real.sqrt (β : ℝ) ≤ 2 ∧ ∀ y : ℝ, y ≤ -Y →
          cΓ * |y| ≤ (interfaceOrbit β).2 y ∧
          (interfaceOrbit β).2 y ≤ CΓ * |y| := by
  obtain ⟨b, a, hb, ha, hba, hLower⟩ :=
    InterfaceParameterWindow.exists_common_bounds J hJ
  obtain ⟨A, hA, hTail⟩ :=
    InterfaceFirstOrderLeft.exists_uniform_first_order_left_bound hb ha hba
  let c : ℝ := Real.sqrt (b / 2) / 4
  have hc : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  refine ⟨Real.sqrt b, Real.sqrt b, A + 2, max R 1,
    Real.sqrt_pos.mpr hb, Real.sqrt_pos.mpr hb, by linarith only [hA],
    le_max_left _ _, le_max_right _ _, ?_⟩
  intro β hβ
  have hbβ := hLower β (subset_closure hβ)
  have hklo := Real.sqrt_le_sqrt hbβ
  have hkhi : Real.sqrt (β : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  refine ⟨hklo, hkhi, ?_⟩
  intro y hy
  have hy1 : y ≤ -1 := by linarith only [hy, le_max_right R 1]
  have hy0 : y ≤ 0 := by linarith only [hy1]
  have hyabs : 1 ≤ |y| := by rw [abs_of_nonpos hy0]; linarith only [hy1]
  have hU : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hrem := InterfaceLeftGaussian.affine_remainder_nonneg hU y
  have hl : Real.sqrt (β : ℝ) * |y| ≤ (interfaceOrbit β).2 y := by
    rw [abs_of_nonpos hy0]
    linarith only [hrem]
  have ht := hTail β hbβ (interfaceOrbit β) hU y hy1
  have hremabs : |(interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y| ≤
      A * Real.exp (-c * y ^ 2) := by
    dsimp only [c]
    linarith only [ht, abs_nonneg ((interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit β).1 y),
      abs_nonneg (deriv (interfaceOrbit β).2 y + Real.sqrt (β : ℝ))]
  have he : Real.exp (-c * y ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg y))
  have hAE : A * Real.exp (-c * y ^ 2) ≤ A := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hA.le
  have hremupper : (interfaceOrbit β).2 y + Real.sqrt (β : ℝ) * y ≤ A :=
    (le_abs_self _).trans (hremabs.trans hAE)
  have hA_mul : A ≤ A * |y| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hyabs hA.le
  have hkmul := mul_le_mul_of_nonneg_right hkhi (abs_nonneg y)
  refine ⟨(mul_le_mul_of_nonneg_right hklo (abs_nonneg y)).trans hl, ?_⟩
  rw [abs_of_nonpos hy0] at hkmul hA_mul ⊢
  nlinarith only [hremupper, hA_mul, hkmul]

/-- The source relation a=(k−1)/2 gives the exact h0 Gaussian power. -/
theorem source_model_square_density (k : ℝ) {x : ℝ} (hx : 0 < x) :
    x * density ((k - 1) / 2) (k / 2) x ^ 2 = density k k x := by
  have hp : x * (x ^ ((k - 1) / 2) * x ^ ((k - 1) / 2)) = x ^ k := by
    calc
      x * (x ^ ((k - 1) / 2) * x ^ ((k - 1) / 2)) =
          x ^ (1 : ℝ) * (x ^ ((k - 1) / 2) * x ^ ((k - 1) / 2)) := by rw [Real.rpow_one]
      _ = x ^ (1 + ((k - 1) / 2 + (k - 1) / 2)) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      _ = x ^ k := by
        congr 1
        ring
  have he : Real.exp (-(k / 2) * x ^ 2) * Real.exp (-(k / 2) * x ^ 2) =
      Real.exp (-k * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [density]
  calc
    x * (x ^ ((k - 1) / 2) * Real.exp (-(k / 2) * x ^ 2)) ^ 2 =
        (x * (x ^ ((k - 1) / 2) * x ^ ((k - 1) / 2))) *
          (Real.exp (-(k / 2) * x ^ 2) * Real.exp (-(k / 2) * x ^ 2)) := by ring
    _ = _ := by rw [hp, he]

private theorem coefficient_comparisons
    {x m Γ φ D1 D3 A Alo Ahi cΓ CΓ : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hcΓ : 0 < cΓ) (hCΓ : 0 < CΓ)
    (hAlo : 0 < Alo) (hAhi : 0 < Ahi)
    (hΓ : cΓ * x ≤ Γ ∧ Γ ≤ CΓ * x)
    (hD1 : (10 / 21 : ℝ) * m ≤ D1 ∧ D1 ≤ (12 / 7 : ℝ) * m)
    (hD3 : (10 / 21 : ℝ) * m ≤ D3 ∧ D3 ≤ (12 / 7 : ℝ) * m)
    (hA : Alo ≤ A ∧ A ≤ Ahi) (hφ : φ = A * D1) :
    0 < 4 * Γ * φ * D3 ∧
      (4 * cΓ * Alo * (10 / 21 : ℝ) ^ 2) * (x * m ^ 2) ≤ 4 * Γ * φ * D3 ∧
      4 * Γ * φ * D3 ≤ (4 * CΓ * Ahi * (12 / 7 : ℝ) ^ 2) * (x * m ^ 2) ∧
      0 ≤ 2 * φ ^ 2 ∧
      2 * φ ^ 2 ≤ ((9 * Ahi / (5 * cΓ)) / x) * (4 * Γ * φ * D3) := by
  have hD1pos : 0 < D1 := lt_of_lt_of_le (by positivity) hD1.1
  have hD3pos : 0 < D3 := lt_of_lt_of_le (by positivity) hD3.1
  have hΓpos : 0 < Γ := lt_of_lt_of_le (mul_pos hcΓ hx) hΓ.1
  have hApos : 0 < A := hAlo.trans_le hA.1
  have hφpos : 0 < φ := hφ ▸ mul_pos hApos hD1pos
  have hφlo : Alo * ((10 / 21 : ℝ) * m) ≤ φ := by
    rw [hφ]
    exact mul_le_mul hA.1 hD1.1 (by positivity) hApos.le
  have hφhi : φ ≤ Ahi * ((12 / 7 : ℝ) * m) := by
    rw [hφ]
    exact mul_le_mul hA.2 hD1.2 hD1pos.le hAhi.le
  have hlo : 4 * (cΓ * x) * (Alo * ((10 / 21 : ℝ) * m)) *
      ((10 / 21 : ℝ) * m) ≤ 4 * Γ * φ * D3 := by
    gcongr
    · exact hΓ.1
    · exact hD3.1
  have hhi : 4 * Γ * φ * D3 ≤ 4 * (CΓ * x) *
      (Ahi * ((12 / 7 : ℝ) * m)) * ((12 / 7 : ℝ) * m) := by
    gcongr
    · exact hΓ.2
    · exact hD3.2
  have hloφ : 4 * (cΓ * x) * φ * ((10 / 21 : ℝ) * m) ≤
      4 * Γ * φ * D3 := by
    gcongr
    · exact hΓ.1
    · exact hD3.1
  refine ⟨by positivity, by nlinarith only [hlo], by nlinarith only [hhi],
    by positivity, ?_⟩
  calc
    2 * φ ^ 2 = 2 * φ * φ := by ring
    _ ≤ 2 * φ * (Ahi * ((12 / 7 : ℝ) * m)) :=
      mul_le_mul_of_nonneg_left hφhi (by positivity)
    _ = ((9 * Ahi / (5 * cΓ)) / x) *
        (4 * (cΓ * x) * φ * ((10 / 21 : ℝ) * m)) := by
      field_simp [hcΓ.ne', hx.ne']
      ring
    _ ≤ ((9 * Ahi / (5 * cΓ)) / x) * (4 * Γ * φ * D3) :=
      mul_le_mul_of_nonneg_left hloφ (by positivity)

/-- The literal actual coefficients h0=4ΓΦD3 and r=2Φ² have common positive
Gaussian bounds and the inverse-distance comparison. D1/D3 comparisons and
the actual Φ=A D1 identity are explicit intermediate producer obligations. -/
theorem exists_uniform_actual_magnetic_comparisons
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J))
    (R : ℝ) (hR : 1 ≤ R)
    (D1 D3 : J → C(Iic (-R), ℝ)) (A : J → ℝ)
    (Alo Ahi : ℝ) (hAlo : 0 < Alo) (hAhi : 0 < Ahi)
    (hA : ∀ β, Alo ≤ A β ∧ A β ≤ Ahi)
    (hD1 : ∀ β y, (10 / 21 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val) ≤ D1 β y ∧
      D1 β y ≤ (12 / 7 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val))
    (hD3 : ∀ β y, (10 / 21 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val) ≤ D3 β y ∧
      D3 β y ≤ (12 / 7 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val))
    (hΦ : ∀ β y, (interfaceOrbit β.val).1 y.val = A β * D1 β y) :
    ∃ klo Lh Uh Cr Y : ℝ, 0 < klo ∧ 0 < Lh ∧ 0 < Uh ∧ 0 < Cr ∧
      R ≤ Y ∧ 1 ≤ Y ∧ ∀ (β : J) (y : Iic (-R)), y.val ≤ -Y →
        let k := Real.sqrt (β.val : ℝ)
        let h0 := 4 * (interfaceOrbit β.val).2 y.val * (interfaceOrbit β.val).1 y.val * D3 β y
        let r := 2 * (interfaceOrbit β.val).1 y.val ^ 2
        klo ≤ k ∧ k ≤ 2 ∧ 0 < h0 ∧
          Lh * density k k (-y.val) ≤ h0 ∧ h0 ≤ Uh * density k k (-y.val) ∧
          0 ≤ r ∧ r ≤ (Cr / |y.val|) * h0 := by
  obtain ⟨klo, cΓ, CΓ, Y, hklo, hcΓ, hCΓ, hRY, hY, hΓ⟩ :=
    exists_uniform_gauge_linear_bounds J hJ R
  refine ⟨klo, 4 * cΓ * Alo * (10 / 21 : ℝ) ^ 2,
    4 * CΓ * Ahi * (12 / 7 : ℝ) ^ 2, 9 * Ahi / (5 * cΓ), Y,
    hklo, by positivity, by positivity, by positivity, hRY, hY, ?_⟩
  intro β y hy
  have hy0 : y.val < 0 := by
    have hyle : y.val ≤ -R := y.property
    linarith only [hyle, hR]
  have hx : 0 < -y.val := neg_pos.mpr hy0
  have hβ := hΓ β.val β.property
  have hΓy := hβ.2.2 y.val hy
  rw [abs_of_neg hy0] at hΓy ⊢
  have h := coefficient_comparisons hx
    (density_pos ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) hx)
    hcΓ hCΓ hAlo hAhi hΓy (hD1 β y) (hD3 β y) (hA β) (hΦ β y)
  have hd := source_model_square_density (Real.sqrt (β.val : ℝ)) hx
  dsimp only
  rw [hd] at h
  exact ⟨hβ.1, hβ.2.1, h⟩

end GiantVortex.LeftlineSourceMagneticComparisonsV1

end
