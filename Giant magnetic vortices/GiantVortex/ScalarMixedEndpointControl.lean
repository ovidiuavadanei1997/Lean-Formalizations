module

public import GiantVortex.ScalarMixedEndpointAdjustment
public import GiantVortex.ContinuousIntervalMixedInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact endpoint adjustment and positivity by reduction of order. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedEndpointControl
open ScalarReductionOfOrder ScalarMixedKernelIntegral

theorem denominator_bounds {z : ℝ} (hz : |z| ≤ 1 / 2) :
    0 < 1 + z ∧ 1 / 2 ≤ 1 + z ∧ 1 + z ≤ 2 := by
  have h := abs_le.mp hz
  exact ⟨by linarith only [h.1], by linarith only [h.1], by linarith only [h.2]⟩

/-- Exact endpoint values and the quantitative nonvanishing denominator. -/
theorem terminal_control {d ell σ : ℝ} (hd : 0 < d)
    (hsmall : |σ * d * ell| ≤ 1 / 2) :
    let ε := -σ * d ^ 2 / (1 + σ * d * ell)
    let r := d + ε * ell
    ε = -σ * d * r ∧ r = d / (1 + σ * d * ell) ∧
      d / 2 ≤ r ∧ r ≤ 2 * d ∧ 0 < r ∧ |ε| ≤ 2 * |σ| * d ^ 2 := by
  have hz := denominator_bounds hsmall
  have hi := endpoint_parameter_identities d ell σ hz.1.ne'
  dsimp only at hi ⊢
  have hlo : d / 2 ≤ d / (1 + σ * d * ell) := div_le_div_of_nonneg_left hd.le hz.1 hz.2.2
  have hhi : d / (1 + σ * d * ell) ≤ 2 * d := (div_le_iff₀ hz.1).2 (by nlinarith only [hz.2.1, hd])
  have hr : 0 < d + (-σ * d ^ 2 / (1 + σ * d * ell)) * ell := hi.2 ▸ div_pos hd hz.1
  have heps : |(-σ * d ^ 2 / (1 + σ * d * ell))| ≤ 2 * |σ| * d ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos hd, abs_of_pos hz.1]
    apply (div_le_iff₀ hz.1).2
    nlinarith only [mul_le_mul_of_nonneg_left hz.2.1 (mul_nonneg (abs_nonneg σ) (sq_nonneg d))]
  exact ⟨hi.1, hi.2, hi.2 ▸ hlo, hi.2 ▸ hhi, hr, heps⟩

/-- Positivity propagates leftward through the monotone reduction-of-order quotient. -/
theorem adjustment_positive {K T ε : ℝ} {d : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpos : ∀ x ∈ Icc K T, 0 < d x)
    (hT : 0 < d T + ε * companion d K T) :
    ∀ x ∈ Icc K T, 0 < d x + ε * companion d K x := by
  have hci : ContinuousOn (fun s => (d s ^ 2)⁻¹) (Icc K T) :=
    (hdc.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hdpos x hx).ne')
  intro x hx
  have hIx : 0 ≤ ∫ s in K..x, (d s ^ 2)⁻¹ := intervalIntegral.integral_nonneg_of_forall hx.1 (fun s => inv_nonneg.mpr (sq_nonneg (d s)))
  have hIT : (∫ s in K..x, (d s ^ 2)⁻¹) ≤ ∫ s in K..T, (d s ^ 2)⁻¹ := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (Filter.Eventually.of_forall (fun s => inv_nonneg.mpr (sq_nonneg (d s)))) (hci.intervalIntegrable_of_Icc (hx.1.trans hx.2))
  have ht : 0 < 1 + ε * (∫ s in K..T, (d s ^ 2)⁻¹) := (mul_pos_iff_of_pos_left (hdpos T ⟨hx.1.trans hx.2, le_rfl⟩)).1 (by simpa only [companion, mul_add, mul_one, mul_left_comm ε] using hT)
  have hg : 0 < 1 + ε * (∫ s in K..x, (d s ^ 2)⁻¹) := by
    by_cases he : 0 ≤ ε
    · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg he hIx)
    · have hm := mul_le_mul_of_nonpos_left hIT (le_of_not_ge he)
      linarith only [ht, hm]
  simpa only [companion, mul_add, mul_one, mul_left_comm ε] using mul_pos (hdpos x hx) hg

/-- The changed logarithmic slope is exactly the prescribed scalar perturbation. -/
theorem slope_identity {d dp ell ellp σ ε : ℝ}
    (hd : d ≠ 0) (hr : d + ε * ell ≠ 0)
    (hW : ell * dp - ellp * d = -1)
    (hε : ε = -σ * d * (d + ε * ell)) :
    -(dp + ε * ellp) / (d + ε * ell) = -dp / d + σ := by
  apply (div_eq_iff hr).2
  field_simp [hd]
  linear_combination ε * hW - hε

/-- The adjusted positive frame has the prescribed slope and unchanged unit Wronskian. -/
theorem adjusted_frame {K T σ : ℝ} (hKT : K ≤ T) {V d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hdpos : ∀ x ∈ Icc K T, 0 < d x)
    (hsmall : |σ * d T * companion d K T| ≤ 1 / 2) :
    let ell := companion d K
    let ellp := companionJet d dp K
    let ε := -σ * d T ^ 2 / (1 + σ * d T * ell T)
    let r := fun x => d x + ε * ell x
    let rp := fun x => dp x + ε * ellp x
    ε = -σ * d T * r T ∧ d T / 2 ≤ r T ∧ r T ≤ 2 * d T ∧
      |ε| ≤ 2 * |σ| * d T ^ 2 ∧
      -rp T / r T = -dp T / d T + σ ∧
      (∀ x ∈ Icc K T, 0 < r x) ∧
      (∀ x ∈ Icc K T, HasDerivWithinAt r (rp x) (Icc K T) x) ∧
      (∀ x ∈ Icc K T, HasDerivWithinAt rp (V x * r x) (Icc K T) x) ∧
      (∀ x ∈ Icc K T, ell x * rp x - ellp x * r x = -1) := by
  dsimp only
  let ε := -σ * d T ^ 2 / (1 + σ * d T * companion d K T)
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hdpos x hx).ne'
  have ht := terminal_control (hdpos T ⟨hKT, le_rfl⟩) hsmall
  have hc : ContinuousOn d (Icc K T) := fun x hx => (hd x hx).continuousWithinAt
  have hr := adjustment_positive hc hdpos ht.2.2.2.2.1
  have hdr : ∀ x ∈ Icc K T, HasDerivWithinAt (fun y => d y + ε * companion d K y) (dp x + ε * companionJet d dp K x) (Icc K T) x := fun x hx => (hd x hx).add ((hasDerivWithinAt_companion hd hne hx).const_mul ε)
  have hdrp : ∀ x ∈ Icc K T, HasDerivWithinAt (fun y => dp y + ε * companionJet d dp K y) (V x * (d x + ε * companion d K x)) (Icc K T) x := fun x hx => ((hdp x hx).add ((hasDerivWithinAt_companionJet hd hdp hne hx).const_mul ε)).congr_deriv (by ring)
  have hwr : ∀ x ∈ Icc K T, companion d K x * (dp x + ε * companionJet d dp K x) - companionJet d dp K x * (d x + ε * companion d K x) = -1 := by
    intro x hx
    linear_combination companion_wronskian d dp K (hne x hx)
  exact ⟨ht.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.2,
    slope_identity (hne T ⟨hKT, le_rfl⟩) (hr T ⟨hKT, le_rfl⟩).ne'
      (companion_wronskian d dp K (hne T ⟨hKT, le_rfl⟩)) ht.1,
    hr, hdr, hdrp, hwr⟩

/-- The adjusted frame supplies the literal intrinsic inverse, with unrestricted uniqueness. -/
theorem exists_adjusted_inverse {K T σ : ℝ} (hKT : K < T) {V d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hdpos : ∀ x ∈ Icc K T, 0 < d x)
    (hsmall : |σ * d T * companion d K T| ≤ 1 / 2) :
    let ell := companion d K
    let ellp := companionJet d dp K
    let ε := -σ * d T ^ 2 / (1 + σ * d T * ell T)
    let r := fun x => d x + ε * ell x
    let rp := fun x => dp x + ε * ellp x
    ∃ S : C(Icc K T, ℝ) →ₗ[ℝ] IntervalC1.Jet K T,
      ∀ F : C(Icc K T, ℝ),
        (∀ x : Icc K T, IntervalC1.value (S F) x = ScalarMixedGreenCalculus.response r ell (IccExtend hKT.le F) K T x) ∧
        (∀ x : Icc K T, IntervalC1.velocity (S F) x = ScalarMixedGreenCalculus.responseJet r rp ell ellp (IccExtend hKT.le F) K T x) ∧
        (∀ x : Icc K T, IntervalC1.value (S F) x = ∫ s in K..T,
          (if (x : ℝ) ≤ s then -ell x * r s else -r x * ell s) * IccExtend hKT.le F s) ∧
        (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = IntervalC1.velocity (S F) x) ∧
          ∀ x : Icc K T, HasDerivWithinAt g (V x * IntervalC1.value (S F) x + F x) (Icc K T) (x : ℝ)) ∧
        IntervalC1.value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
        (IntervalC1.value (S F) ⟨T, hKT.le, le_rfl⟩ * rp T - IntervalC1.velocity (S F) ⟨T, hKT.le, le_rfl⟩ * r T = 0) ∧
        (∀ z : IntervalC1.Jet K T,
          (∀ y ∈ Ioo K T, HasDerivAt (IccExtend hKT.le (IntervalC1.velocity z))
            (V y * IccExtend hKT.le (IntervalC1.value z) y + IccExtend hKT.le F y) y) →
          IntervalC1.value z ⟨K, le_rfl, hKT.le⟩ = 0 →
          (IntervalC1.value z ⟨T, hKT.le, le_rfl⟩ * rp T - IntervalC1.velocity z ⟨T, hKT.le, le_rfl⟩ * r T = 0) → z = S F) ∧
        (∀ z : IntervalC1.Jet K T,
          (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = IntervalC1.velocity z x) ∧
            ∀ x : Icc K T, HasDerivWithinAt g (V x * IntervalC1.value z x + F x) (Icc K T) (x : ℝ)) →
          IntervalC1.value z ⟨K, le_rfl, hKT.le⟩ = 0 →
          (IntervalC1.value z ⟨T, hKT.le, le_rfl⟩ * rp T - IntervalC1.velocity z ⟨T, hKT.le, le_rfl⟩ * r T = 0) → z = S F) := by
  dsimp only
  have hf := adjusted_frame hKT.le hd hdp hdpos hsmall
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hdpos x hx).ne'
  have hr := hf.2.2.2.2.2.1
  have hdr := hf.2.2.2.2.2.2.1
  have hdrp := hf.2.2.2.2.2.2.2.1
  have hwr := hf.2.2.2.2.2.2.2.2
  obtain ⟨S, _, hS⟩ := ContinuousIntervalMixedInverse.exists_mixedInverse hKT (fun x hx => (hdr x hx).continuousWithinAt) (fun x hx => (hdrp x hx).continuousWithinAt) (continuousOn_companion hd hne) (continuousOn_companionJet hd hdp hne) hdr hdrp (fun _ hx => hasDerivWithinAt_companion hd hne hx) (fun _ hx => hasDerivWithinAt_companionJet hd hdp hne hx) (fun x hx => (hr x hx).ne') (companion_left d K) hwr
  exact ⟨S, hS⟩

end GiantVortex.ScalarMixedEndpointControl
end
