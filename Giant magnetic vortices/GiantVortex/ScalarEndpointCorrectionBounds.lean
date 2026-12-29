module

public import GiantVortex.ScalarGaussianKernelBounds
public import GiantVortex.MagneticEndpointCorrectionBounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar endpoint correction bounds from the actual reduction companion.
The endpoint denominator upper bound is derived from the frame first-jet bound. -/

public section
open Set
namespace GiantVortex.ScalarEndpointCorrection
open ScalarReductionOfOrder

/-- Convert normalized endpoint data using the frame jet bound, deriving its upper denominator. -/
theorem endpoint_scale_bound {D E T B ω : ℝ} (hD : 0 < D)
    (hT : 0 < 1 + T) (hE : |E| ≤ B * (1 + T) * D) :
    |ω| / D ≤ (1 + B) * (|ω| / (|D| + |E| / (1 + T))) := by
  have hden : 0 < |D| + |E| / (1 + T) := by
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr hD.ne') (div_nonneg (abs_nonneg E) hT.le)
  have hfrac : |E| / (1 + T) ≤ B * D := (div_le_iff₀ hT).mpr (by nlinarith only [hE])
  have hupper : |D| + |E| / (1 + T) ≤ (1 + B) * D := by
    simpa only [abs_of_pos hD, add_mul, one_mul, add_comm] using add_le_add_left hfrac D
  have hm := mul_le_mul_of_nonneg_left hupper (div_nonneg (abs_nonneg ω) hden.le)
  rw [div_mul_cancel₀ _ hden.ne'] at hm
  exact (div_le_iff₀ hD).mpr (by nlinarith only [hm])

/-- Multiplication by the terminal decaying mode uniformly controls both companion coordinates. -/
theorem companion_terminal_bounds {K T a B x : ℝ} {d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (ha : 0 < a) (hB : 0 ≤ B)
    (hdc : ContinuousOn d (Icc K T)) (hpos : ∀ s ∈ Icc K T, 0 < d s)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ Real.exp (-a * (v ^ (2 : ℕ) - u ^ (2 : ℕ))))
    (hx : x ∈ Icc K T) (hjet : |dp x| ≤ B * (1 + x) * d x) :
    0 ≤ companion d K x ∧ companion d K x * d T ≤ 1 / a ∧
      |companionJet d dp K x| * d T ≤ B / a + 1 := by
  have hx0 : 0 ≤ x := zero_le_one.trans (hK.trans hx.1)
  have hxp : 0 < 1 + x := by linarith only [hx0]
  have he : Real.exp (-a * (T ^ (2 : ℕ) - x ^ (2 : ℕ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (sub_nonneg.mpr ((sq_le_sq₀ hx0 (hx0.trans hx.2)).mpr hx.2)))
  have hv := companion_gaussian_bound (A := 1) hK ha hdc hpos
    (fun u hu v hv huv => by simpa only [one_mul] using hratio u hu v hv huv)
    hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2
  have hd := companionJet_gaussian_bound (A := 1) hK ha hB hdc hpos
    (fun u hu v hv huv => by simpa only [one_mul] using hratio u hu v hv huv)
    hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2 hjet
  simp only [one_pow, mul_one] at hv hd
  refine ⟨companion_nonneg hx.1 (hpos x hx).le, ?_, ?_⟩
  · exact (hv.trans (mul_le_of_le_one_right
      (div_nonneg zero_le_one (mul_pos ha hxp).le) he)).trans
        (div_le_div_of_nonneg_left zero_le_one ha
          (by nlinarith only [mul_nonneg ha.le hx0]))
  · have hh := hd.trans (mul_le_of_le_one_right
      (div_nonneg (add_nonneg (div_nonneg hB ha.le) zero_le_one) hxp.le) he)
    exact (div_le_div_iff_of_pos_right hxp).mp hh

/-- Transfer a bound after multiplication by a positive scale to a scaled source. -/
theorem scaled_product_bound {ω D y M C : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (hscale : |ω| / D ≤ M) (hy : |y| * D ≤ C) : |-ω * y| ≤ M * C := by
  rw [abs_mul, abs_neg]
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mp hscale)
    (abs_nonneg y), mul_le_mul_of_nonneg_left hy hM]

/-- Both terms in the differentiated inverse square-root conjugation are retained. -/
theorem inverse_sqrt_coordinate_bound {u y yp A B : ℝ} (hu : 1 ≤ u)
    (hB : 0 ≤ B) (hy : |y| ≤ A) (hyp : |yp| ≤ B) :
    |y / Real.sqrt u| ≤ A + B ∧
      |yp / Real.sqrt u + y / (2 * u * Real.sqrt u)| ≤ A + B := by
  have hs : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu
  have hv : |y / Real.sqrt u| ≤ A := by
    simpa only [abs_div, abs_of_nonneg (Real.sqrt_nonneg u)] using (div_le_self (abs_nonneg y) hs).trans hy
  have hp : |yp / Real.sqrt u| ≤ B := by
    simpa only [abs_div, abs_of_nonneg (Real.sqrt_nonneg u)] using (div_le_self (abs_nonneg yp) hs).trans hyp
  have hden : 1 ≤ 2 * u * Real.sqrt u :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hu]) hs
  have hv2 : |y / (2 * u * Real.sqrt u)| ≤ A := by
    simpa only [abs_div, abs_of_nonneg (zero_le_one.trans hden)] using (div_le_self (abs_nonneg y) hden).trans hy
  exact ⟨hv.trans (le_add_of_nonneg_right hB),
    (abs_add_le _ _).trans (by linarith only [hp, hv2])⟩

/-- The source scalar correction satisfies a uniform Gaussian sum-norm bound. -/
theorem jetNorm_bound {K T R a B c p ω : ℝ} {d dp : ℝ → ℝ}
    (hK : 1 ≤ K) (hKT : K < T) (hhalf : 2 * T ≤ R) (hR : 2 ≤ R)
    (ha : 0 < a) (hB : 0 ≤ B) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hdc : ContinuousOn d (Icc K T)) (hpos : ∀ s ∈ Icc K T, 0 < d s)
    (hratio : ∀ u ∈ Icc K T, ∀ v ∈ Icc K T, u ≤ v →
      d v / d u ≤ Real.exp (-a * (v ^ (2 : ℕ) - u ^ (2 : ℕ))))
    (hjet : ∀ x ∈ Icc K T, |dp x| ≤ B * (1 + x) * d x)
    (P : IntervalC1.Jet K T)
    (hP : ∀ x : Icc K T,
      IntervalC1.value P x = (-ω * companion d K x) / Real.sqrt (R - x) ∧
      IntervalC1.velocity P x = (-ω * companionJet d dp K x) / Real.sqrt (R - x) +
        (-ω * companion d K x) / (2 * (R - x) * Real.sqrt (R - x))) :
    IntervalGaussian.jetNorm (by linarith only [hK]) c p P ≤
      2 * (1 + B) * (1 / a + B / a + 1) * Real.exp (c * T ^ (2 : ℕ)) *
        (|ω| / (|d T| + |dp T| / (1 + T))) := by
  let Q := |ω| / (|d T| + |dp T| / (1 + T))
  let M := (1 + B) * Q
  let C := 1 / a + B / a + 1
  have hQ : 0 ≤ Q := div_nonneg (abs_nonneg ω)
    (add_nonneg (abs_nonneg (d T)) (div_nonneg (abs_nonneg (dp T))
      (by linarith only [hK, hKT])))
  have hM : 0 ≤ M := mul_nonneg (add_nonneg zero_le_one hB) hQ
  have hC : 0 ≤ C := add_nonneg
    (add_nonneg (div_nonneg zero_le_one ha.le) (div_nonneg hB ha.le)) zero_le_one
  have hscale : |ω| / d T ≤ M := endpoint_scale_bound
    (hpos T ⟨hKT.le, le_rfl⟩) (by linarith only [hK, hKT]) (hjet T ⟨hKT.le, le_rfl⟩)
  have hsum : M * (1 / a) + M * (B / a + 1) = M * C := by dsimp only [C]; ring
  have hcoords : ∀ x : Icc K T, |IntervalC1.value P x| ≤ M * C ∧
      |IntervalC1.velocity P x| ≤ M * C := by
    intro x
    obtain ⟨hell, hv, hd⟩ := companion_terminal_bounds hK ha hB hdc hpos hratio
      x.property (hjet x x.property)
    have hy := scaled_product_bound (hpos T ⟨hKT.le, le_rfl⟩) hM hscale
      (show |companion d K x| * d T ≤ 1 / a by
        simpa only [abs_of_nonneg hell] using hv)
    have hyp := scaled_product_bound (hpos T ⟨hKT.le, le_rfl⟩) hM hscale hd
    have hbound := inverse_sqrt_coordinate_bound
      (show 1 ≤ R - (x : ℝ) by linarith only [hhalf, hR, x.property.2])
      (mul_nonneg hM (add_nonneg (div_nonneg hB ha.le) zero_le_one)) hy hyp
    simpa only [(hP x).1, (hP x).2, hsum] using hbound
  have hb := MagneticEndpointCorrection.gaussian_norm_le_of_uniform_bound
    (zero_le_one.trans hK) hc hp (mul_nonneg hM hC) P
    (fun x => (hcoords x).1) (fun x => (hcoords x).2)
  convert hb using 1
  dsimp only [M, Q, C]
  ring

end GiantVortex.ScalarEndpointCorrection
end
