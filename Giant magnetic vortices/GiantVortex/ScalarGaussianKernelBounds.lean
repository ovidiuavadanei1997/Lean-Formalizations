module

public import GiantVortex.GaussianIntervalMoments
public import GiantVortex.ScalarReductionOfOrder
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Generic Gaussian envelopes for finite reduction-of-order companions. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarReductionOfOrder

/-- The diagonal companion product is a squared-ratio integral. -/
theorem companion_mul_self_eq_integral_ratio_sq (d : ℝ → ℝ) (K x : ℝ) :
    companion d K x * d x = ∫ s in K..x, (d x / d s) ^ 2 := by
  have hi := intervalIntegral.integral_const_mul (μ := volume) (a := K) (b := x)
    (d x ^ 2) (fun s : ℝ => (d s ^ 2)⁻¹)
  have heq : (fun s : ℝ => d x ^ 2 * (d s ^ 2)⁻¹) = (fun s : ℝ => (d x / d s) ^ 2) := by
    funext s
    rw [div_pow, div_eq_mul_inv]
  rw [heq] at hi
  rw [hi, companion]
  ring

/-- A Gaussian ratio envelope controls the diagonal reduction companion. -/
theorem companion_diagonal_gaussian_bound {d : ℝ → ℝ} {K T A c x : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ s ∈ Icc K T, 0 < d s)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-c * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) :
    companion d K x * d x ≤ A ^ 2 / (c * (1 + x)) := by
  have hsub : Icc K x ⊆ Icc K T := fun s hs => ⟨hs.1, hs.2.trans hx.2⟩
  have hcont : ContinuousOn (fun s : ℝ => (d x / d s) ^ 2) (Icc K x) :=
    (continuousOn_const.div (hdc.mono hsub) (fun s hs => (hdpos s (hsub hs)).ne')).pow 2
  have hgauss : Continuous (fun s : ℝ => A ^ 2 * Real.exp (-(2 * c) * (x ^ 2 - s ^ 2))) := by
    fun_prop
  have hcomp : ∀ s ∈ Icc K x,
      (d x / d s) ^ 2 ≤ A ^ 2 * Real.exp (-(2 * c) * (x ^ 2 - s ^ 2)) := by
    intro s hs
    have hh := pow_le_pow_left₀ (div_nonneg (hdpos x hx).le (hdpos s (hsub hs)).le)
      (hratio s (hsub hs) x hx hs.2) 2
    have heq : (A * Real.exp (-c * (x ^ 2 - s ^ 2))) ^ 2 =
        A ^ 2 * Real.exp (-(2 * c) * (x ^ 2 - s ^ 2)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    exact heq ▸ hh
  have hint := intervalIntegral.integral_mono_on (μ := volume) hx.1
    (hcont.intervalIntegrable_of_Icc hx.1) (hgauss.intervalIntegrable K x) hcomp
  have hm := mul_le_mul_of_nonneg_left
    (GiantVortex.GaussianInterval.backward_gaussian_moment (by positivity : 0 < 2 * c) hK hx.1)
    (sq_nonneg A)
  rw [intervalIntegral.integral_const_mul] at hint
  have hcoef : A ^ 2 * (2 / (2 * c * (1 + x))) = A ^ 2 / (c * (1 + x)) := by
    have hxp : (1 + x) ≠ 0 := ne_of_gt (by linarith only [hK, hx.1])
    field_simp [hc.ne', hxp]
  rw [hcoef] at hm
  rw [companion_mul_self_eq_integral_ratio_sq]
  exact hint.trans hm

/-- The diagonal companion bound propagates to an ordered pair of points. -/
theorem companion_gaussian_bound {d : ℝ → ℝ} {K T A c x y : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ s ∈ Icc K T, 0 < d s)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-c * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) (hy : y ∈ Icc K T) (hxy : x ≤ y) :
    companion d K x * d y ≤
      A ^ 3 / (c * (1 + x)) * Real.exp (-c * (y ^ 2 - x ^ 2)) := by
  have hdiag := companion_diagonal_gaussian_bound hK hc hdc hdpos hratio hx
  have hxp : 0 < 1 + x := by linarith only [hK, hx.1]
  have hh := mul_le_mul hdiag (hratio x hx y hy hxy)
    (div_nonneg (hdpos y hy).le (hdpos x hx).le)
    (div_nonneg (sq_nonneg A) (mul_pos hc hxp).le)
  have hid : companion d K x * d y = (companion d K x * d x) * (d y / d x) := by
    field_simp [(hdpos x hx).ne']
  rw [← hid] at hh
  convert hh using 1
  ring

/-- Nonnegativity of the reduction companion on a rightward interval. -/
theorem companion_nonneg {d : ℝ → ℝ} {K x : ℝ}
    (hKx : K ≤ x) (hdx : 0 ≤ d x) : 0 ≤ companion d K x := by
  exact mul_nonneg hdx (intervalIntegral.integral_nonneg_of_forall hKx
    (fun s => inv_nonneg.mpr (sq_nonneg (d s))))

/-- An absolute logarithmic-derivative bound transfers to the reduction companion. -/
theorem companionJet_mul_bound {d dp : ℝ → ℝ} {K x L : ℝ}
    (hKx : K ≤ x) (hdx : 0 < d x) (hbound : |dp x| ≤ L * d x) :
    |companionJet d dp K x| * d x ≤ L * (companion d K x * d x) + 1 := by
  let I : ℝ := ∫ s in K..x, (d s ^ 2)⁻¹
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hKx
    (fun s => inv_nonneg.mpr (sq_nonneg (d s)))
  have ha := abs_add_le (dp x * I) ((d x)⁻¹)
  rw [abs_mul, abs_of_nonneg hI, abs_of_pos (inv_pos.mpr hdx)] at ha
  have hs := mul_le_mul_of_nonneg_right ha hdx.le
  have hcancel : (|dp x| * I + (d x)⁻¹) * d x = |dp x| * (I * d x) + 1 := by
    field_simp [hdx.ne']
  rw [hcancel] at hs
  have hm := mul_le_mul_of_nonneg_right hbound (mul_nonneg hI hdx.le)
  have hid : L * d x * (I * d x) + 1 = L * (companion d K x * d x) + 1 := by
    dsimp only [companion, I]
    ring
  exact (hs.trans (add_le_add hm (le_refl (1 : ℝ)))).trans_eq hid

/-- A Gaussian ratio envelope and a first-jet bound control the companion jet. -/
theorem companionJet_gaussian_bound {d dp : ℝ → ℝ} {K T A B c x y : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ s ∈ Icc K T, 0 < d s)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-c * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) (hy : y ∈ Icc K T) (hxy : x ≤ y)
    (hjet : |dp x| ≤ B * (1 + x) * d x) :
    |companionJet d dp K x| * d y / (1 + x) ≤
      ((B * A ^ 2 / c + 1) * A / (1 + x)) * Real.exp (-c * (y ^ 2 - x ^ 2)) := by
  have hxp : 0 < 1 + x := by linarith only [hK, hx.1]
  have hdiag := companion_diagonal_gaussian_bound hK hc hdc hdpos hratio hx
  have hjetdiag := companionJet_mul_bound hx.1 (hdpos x hx) hjet
  have hscale := mul_le_mul_of_nonneg_left hdiag (mul_nonneg hB hxp.le)
  have hcoef : B * (1 + x) * (A ^ 2 / (c * (1 + x))) = B * A ^ 2 / c := by
    field_simp [hc.ne', hxp.ne']
  rw [hcoef] at hscale
  have hjetbound : |companionJet d dp K x| * d x ≤ B * A ^ 2 / c + 1 :=
    hjetdiag.trans (add_le_add hscale (le_refl (1 : ℝ)))
  have hC : 0 ≤ B * A ^ 2 / c + 1 := by positivity
  have hh := mul_le_mul hjetbound (hratio x hx y hy hxy)
    (div_nonneg (hdpos y hy).le (hdpos x hx).le) hC
  have hid : |companionJet d dp K x| * d y =
      (|companionJet d dp K x| * d x) * (d y / d x) := by
    field_simp [(hdpos x hx).ne']
  rw [← hid] at hh
  have hdiv := div_le_div_of_nonneg_right hh hxp.le
  convert hdiv using 1
  ring

/-- A first-jet bound at the right point multiplies the companion value estimate. -/
theorem solutionJet_companion_gaussian_bound {d dp : ℝ → ℝ} {K T A B c x y : ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ s ∈ Icc K T, 0 < d s)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ A * Real.exp (-c * (v ^ 2 - u ^ 2)))
    (hx : x ∈ Icc K T) (hy : y ∈ Icc K T) (hxy : x ≤ y)
    (hjet : |dp y| ≤ B * (1 + y) * d y) :
    |dp y| * companion d K x / (1 + y) ≤
      B * (A ^ 3 / (c * (1 + x)) * Real.exp (-c * (y ^ 2 - x ^ 2))) := by
  have hyp : 0 < 1 + y := by linarith only [hK, hy.1]
  have hcomp : 0 ≤ companion d K x := companion_nonneg hx.1 (hdpos x hx).le
  have hm := mul_le_mul_of_nonneg_right hjet hcomp
  have hn : |dp y| * companion d K x / (1 + y) ≤ B * (companion d K x * d y) := by
    apply (div_le_iff₀ hyp).2
    nlinarith only [hm]
  have hvalue := companion_gaussian_bound hK hc hdc hdpos hratio hx hy hxy
  exact hn.trans (mul_le_mul_of_nonneg_left hvalue hB)

end GiantVortex.ScalarReductionOfOrder
end
