module

public import GiantVortex.ModifiedBesselGrowingExpansion
public import GiantVortex.ModifiedBesselRecessiveExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leading terms of the two radial Green kernels on the exterior triangle.
The growing and recessive mode products have opposite exponents. Differentiating
in the inner radius changes their difference to a negative sum. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

private noncomputable def leadK (x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)

private noncomputable def leadI (x : ℝ) : ℝ :=
  Real.exp x / Real.sqrt (2 * Real.pi * x)

private theorem recessive_bounds {q z : ℝ} (ν : Fin 2) (hx : 8 ≤ q * z) :
    let f := fun w : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * w) * Real.cosh t)
    let L := leadK (q * z)
    |f z - L| ≤ 28 / (q * z) * L ∧
      ∃ a : ℝ, deriv f z = -q * a ∧ |a - L| ≤ 28 / (q * z) * L := by
  intro f L
  have hp : 0 < q * z := by linarith only [hx]
  let x : Ioi (0 : ℝ) := ⟨q * z, hp⟩
  have hL : 0 ≤ L := by unfold L leadK; positivity
  obtain ⟨h₀, h₁⟩ := K_gaussian_relative x (by change 2 ≤ q * z; linarith only [hx])
  change |K 0 x - L| ≤ 2 / (q * z) * L at h₀
  change |K 1 x - L| ≤ 2 / (q * z) * L at h₁
  have hw : 2 / (q * z) * L ≤ 28 / (q * z) * L :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hp.le) hL
  have ha := (hasDerivAt_id' z).const_mul q
  fin_cases ν
  · have hf : f = (fun w : ℝ => ∫ t in Ioi (0 : ℝ),
        Real.exp (-(q * w) * Real.cosh t)) := by
      change (fun w : ℝ => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ 0 * Real.exp (-(q * w) * Real.cosh t)) = _
      simp only [pow_zero, one_mul]
    rw [hf]
    refine ⟨?_, K 1 x, ?_, h₁.trans hw⟩
    · rw [K_zero_eq_integral] at h₀
      exact h₀.trans hw
    · refine ((hasDerivAt_integral_K_zero x).comp z ha).deriv.trans ?_
      ring
  · have hf : f = (fun w : ℝ => ∫ t in Ioi (0 : ℝ),
        Real.cosh t * Real.exp (-(q * w) * Real.cosh t)) := by
      change (fun w : ℝ => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ 1 * Real.exp (-(q * w) * Real.cosh t)) = _
      simp only [pow_one]
    rw [hf]
    refine ⟨?_, K 0 x + K 1 x / (q * z), ?_, ?_⟩
    · rw [K_one_eq_integral] at h₁
      exact h₁.trans hw
    · refine ((hasDerivAt_integral_K_one x).comp z ha).deriv.trans ?_
      change -(K 0 x + K 1 x / (q * z)) * (q * 1) = _
      ring
    · have hsmall : 2 / (q * z) * L ≤ L :=
        mul_le_of_le_one_left hL ((div_le_iff₀ hp).mpr (by linarith only [hx]))
      have hK : |K 1 x| ≤ 2 * L := by
        obtain ⟨hl, hu⟩ := abs_le.mp (h₁.trans hsmall)
        exact abs_le.mpr ⟨by linarith only [hl, hL], by linarith only [hu]⟩
      rw [add_sub_right_comm]
      refine (abs_add_le _ _).trans ((add_le_add h₀ (show |K 1 x / (q * z)| ≤ (2 * L) / (q * z) from ?_)).trans ?_)
      · rw [abs_div, abs_of_pos hp]
        exact div_le_div_of_nonneg_right hK hp.le
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [hL]) hp.le

private theorem growing_bounds {q z : ℝ} (ν : Fin 2) (hx : 8 ≤ q * z) :
    let g := fun w : ℝ => I ν.val (q * w)
    let L := leadI (q * z)
    |g z - L| ≤ 28 / (q * z) * L ∧
      ∃ b : ℝ, deriv g z = q * b ∧ |b - L| ≤ 28 / (q * z) * L := by
  intro g L
  have h := I_gaussian_relative (q * z) hx ν
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h, deriv (I ν.val) (q * z),
    ?_, (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩
  have hb := (hasDerivAt_I ν.val (q * z)).differentiableAt.hasDerivAt
  refine (hb.comp z ((hasDerivAt_id' z).const_mul q)).deriv.trans ?_
  ring

private theorem product_bound {x y a b v : ℝ} (hx : 8 ≤ x) (hy : 8 ≤ y) (hv : 0 ≤ v)
    (ha : |a - leadK x| ≤ 28 / x * leadK x)
    (hb : |b - leadI y| ≤ 28 / y * leadI y) :
    |v * (a * b) - v * (leadK x * leadI y)| ≤
      140 * (1 / x + 1 / y) * (v * (leadK x * leadI y)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hy0 : 0 < y := by linarith only [hy]
  have hA : 0 ≤ leadK x := by unfold leadK; positivity
  have hB : 0 ≤ leadI y := by unfold leadI; positivity
  have hbb : |b| ≤ 5 * leadI y := by
    have hm : 28 / y ≤ 4 := (div_le_iff₀ hy0).mpr (by linarith only [hy])
    obtain ⟨hl, hu⟩ := abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hm hB))
    exact abs_le.mpr ⟨by linarith only [hl, hB], by linarith only [hu]⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hv,
    show a * b - leadK x * leadI y = (a - leadK x) * b + leadK x * (b - leadI y) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hv).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA]
  have hb' : |b - leadI y| ≤ 140 / y * leadI y :=
    hb.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hy0.le) hB)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ha hbb (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hb' hA)) hv).trans ?_
  exact le_of_eq (by ring)

private theorem leading_product {x y q u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (hu : 0 < u) (hv : 0 < v) (hxy : x * y = q ^ 2 * u * v) :
    v * (leadK x * leadI y) =
      Real.sqrt (v / u) / (2 * q) * Real.exp (y - x) := by
  have hc : v * (Real.sqrt (Real.pi / (2 * x)) / Real.sqrt (2 * Real.pi * y)) =
      Real.sqrt (v / u) / (2 * q) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [hxy]
  unfold leadK leadI
  rw [← hc, sub_eq_add_neg, Real.exp_add]
  ring

private theorem sinh_error {v a b c d L t q Z : ℝ}
    (h₁ : |v * (a * b) - L / (2 * q) * Real.exp t| ≤ Z)
    (h₂ : |v * (c * d) - L / (2 * q) * Real.exp (-t)| ≤ Z) :
    |v * (a * b - c * d) - L * Real.sinh t / q| ≤ Z + Z := by
  rw [Real.sinh_eq, show v * (a * b - c * d) - L * ((Real.exp t - Real.exp (-t)) / 2) / q =
      (v * (a * b) - L / (2 * q) * Real.exp t) -
        (v * (c * d) - L / (2 * q) * Real.exp (-t)) by ring]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

private theorem cosh_error {v a b c d L t q Z : ℝ} (hq : 0 < q)
    (h₁ : |v * (a * b) - L / (2 * q) * Real.exp t| ≤ Z)
    (h₂ : |v * (c * d) - L / (2 * q) * Real.exp (-t)| ≤ Z) :
    |v * (-q * a * b - q * c * d) + L * Real.cosh t| ≤ q * (Z + Z) := by
  rw [Real.cosh_eq, show v * (-q * a * b - q * c * d) +
      L * ((Real.exp t + Real.exp (-t)) / 2) =
      -q * ((v * (a * b) - L / (2 * q) * Real.exp t) +
        (v * (c * d) - L / (2 * q) * Real.exp (-t))) by field_simp; ring,
    abs_mul, abs_neg, abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hq.le

private theorem sum_bound {ρ q u v L t : ℝ} (hρ : 0 < ρ) (hq : ρ ≤ q)
    (hq4 : q ≤ 4) (hu : 0 < u) (hv : 0 < v) (hL : 0 ≤ L) :
    let Z := 140 * (1 / (q * u) + 1 / (q * v)) * (L / (2 * q) * Real.exp t)
    Z + Z + q * (Z + Z) ≤ 700 / ρ ^ 2 * Real.exp t * L * (1 / u + 1 / v) := by
  intro Z
  have hp := hρ.trans_le hq
  have hz : 0 ≤ Z := by unfold Z; positivity
  calc
    _ ≤ 10 * Z := by linarith only [mul_le_mul_of_nonneg_right hq4 hz]
    _ = 700 / q ^ 2 * Real.exp t * L * (1 / u + 1 / v) := by
      unfold Z
      field_simp
      ring
    _ ≤ _ := by
      have hd : 700 / q ^ 2 ≤ 700 / ρ ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hρ.le hq 2)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
          (Real.exp_pos _).le) hL) (by positivity)

/-- Exterior Green kernel and inner-radius derivative at the two radial orders,
uniform for rates between a positive lower bound and four. -/
theorem normalized_kernel_leading_form {ρ : ℝ} (hρ : 0 < ρ) (q u v : ℝ) (ν : Fin 2)
    (hq : ρ ≤ q) (hq4 : q ≤ 4) (hu : 0 < u) (huv : u ≤ v) (hx : 8 ≤ q * u) :
    let f := fun w : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-(q * w) * Real.cosh t)
    let g := fun w : ℝ => I ν.val (q * w)
    let L := Real.sqrt (v / u)
    let d := v - u
    |v * (f u * g v - g u * f v) - L * Real.sinh (q * d) / q| +
        |v * (deriv f u * g v - deriv g u * f v) + L * Real.cosh (q * d)| ≤
      700 / ρ ^ 2 * Real.exp (q * d) * L * (1 / u + 1 / v) := by
  intro f g L d
  have hp := hρ.trans_le hq
  have hv := hu.trans_le huv
  have hx0 := mul_pos hp hu
  have hy0 := mul_pos hp hv
  have hy := hx.trans (mul_le_mul_of_nonneg_left huv hp.le)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  let Z := 140 * (1 / (q * u) + 1 / (q * v)) * (L / (2 * q) * Real.exp (q * d))
  obtain ⟨hfu, a, hda, ha⟩ := recessive_bounds ν hx
  obtain ⟨hgu, b, hdb, hb⟩ := growing_bounds ν hx
  have hfv := (recessive_bounds ν hy).1
  have hgv := (growing_bounds ν hy).1
  have forward (A : ℝ) (hA : |A - leadK (q * u)| ≤ 28 / (q * u) * leadK (q * u)) :
      |v * (A * g v) - L / (2 * q) * Real.exp (q * d)| ≤ Z := by
    have h := product_bound hx hy hv.le hA hgv
    rw [leading_product hx0 hy0 hp hu hv (by ring), ← mul_sub] at h
    exact h
  have backward (B : ℝ) (hB : |B - leadI (q * u)| ≤ 28 / (q * u) * leadI (q * u)) :
      |v * (B * f v) - L / (2 * q) * Real.exp (-(q * d))| ≤ Z := by
    have h := product_bound hy hx hv.le hfv hB
    rw [leading_product hy0 hx0 hp hu hv (by ring),
      show q * u - q * v = -(q * d) by unfold d; ring, mul_comm _ B,
      add_comm (1 / (q * v))] at h
    have ht : 0 ≤ q * d := mul_nonneg hp.le (sub_nonneg.mpr huv)
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_self ht))
        (by positivity)) (by positivity))
  change deriv f u = -q * a at hda
  change deriv g u = q * b at hdb
  rw [hda, hdb]
  exact (add_le_add (sinh_error (forward (f u) hfu) (backward (g u) hgu))
    (cosh_error hp (forward a ha) (backward b hb))).trans (sum_bound hρ hq hq4 hu hv hL)

end GiantVortex.ModifiedBessel
end
