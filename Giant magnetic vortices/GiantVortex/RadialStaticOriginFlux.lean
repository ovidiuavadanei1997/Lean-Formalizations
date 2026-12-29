module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.RadialMagneticEndpoint
import GiantVortex.RadialScalarMonotonicityOfMinimum
import GiantVortex.PositiveEndpointComparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control of the scalar Frobenius defect through its weighted first-order equation. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialStatic

private theorem magnetic_square_bound {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ioi (0 : ℝ), 1 - U.2 x ^ 2 ≤ M * x ^ 2 := by
  obtain ⟨c, hc, hlim⟩ := RadialMagnetic.exists_negative_weighted_deriv_limit_of_minimum hn hU hmin
  have hg := (RadialMagnetic.magnetic_monotonicity_of_minimum hn hU hmin).1
  have ha := (RadialVariation.magnetic_regularity_of_minimum hn hU hmin).1
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hzero : Tendsto (fun r => U.2 r - c / 2 * r ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using
      hU.2.2.2.2.2.1.sub ((tendsto_const_nhds (x := c / 2)).mul (hr.pow 2))
  refine ⟨-c, neg_pos.mpr hc, ?_⟩
  intro x hx
  have hd : ∀ y ∈ Ioc 0 x, HasDerivAt (fun r => U.2 r - c / 2 * r ^ 2)
      (y * (y⁻¹ * deriv U.2 y - c)) y := by
    intro y hy
    convert ((ha.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hy.1)).hasDerivAt.fun_sub
      (((hasDerivAt_id' y).pow 2).const_mul (c / 2)) using 1
    field_simp [hy.1.ne']
    ring
  have hb := RadialOrigin.limit_le_of_deriv_nonneg hd
    (fun y hy => mul_nonneg hy.1.le
      (sub_nonneg.mpr (RadialMagnetic.zero_limit_le_of_monotone hg hlim hy.1))) hzero x ⟨hx, le_rfl⟩
  nlinarith only [hb, sq_nonneg (U.2 x - 1)]

private theorem coefficient_bound {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Ioi (0 : ℝ),
      (n : ℝ) ^ 2 * ((1 - U.2 x ^ 2) / x ^ 2) + β * (1 - U.1 x ^ 2) ∈ Icc 0 K := by
  obtain ⟨M, hM, hm⟩ := magnetic_square_bound hn hU hmin
  have ha := (RadialMagnetic.magnetic_monotonicity_of_minimum hn hU hmin).2.2.2
  have hφ := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  refine ⟨(n : ℝ) ^ 2 * M + β, by positivity, ?_⟩
  intro x hx
  obtain ⟨hφ0, ha0⟩ := hU.2.2.2.1 x hx
  have h1 {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1) : 0 ≤ 1 - a ^ 2 :=
    sub_nonneg.mpr (by simpa only [one_pow] using pow_le_pow_left₀ h h' 2)
  exact ⟨add_nonneg
      (mul_nonneg (sq_nonneg _) (div_nonneg (h1 ha0 (ha x hx)) (sq_nonneg _)))
      (mul_nonneg hβ.le (h1 hφ0 (hφ x hx))),
    add_le_add (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (sq_pos_of_pos hx)).mpr (hm x hx)) (sq_nonneg _))
      (mul_le_of_le_one_right hβ.le (sub_le_self 1 (sq_nonneg _)))⟩

private theorem weighted_defect_deriv {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun r => r ^ n * ((n : ℝ) * U.1 r - r * deriv U.1 r))
      (x ^ n * x * U.1 x * ((n : ℝ) ^ 2 * ((1 - U.2 x ^ 2) / x ^ 2) +
        β * (1 - U.1 x ^ 2))) x := by
  obtain ⟨hφ, hd⟩ := RadialVariation.scalar_regularity_of_minimum hU hmin
  have h := ((hφ.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  convert ((hasDerivAt_id' x).pow n).fun_mul
    ((h.const_mul (n : ℝ)).fun_sub (hd x hx)) using 1
  simp only [Pi.pow_apply, pow_sub₀ x hx.ne' hn, pow_one]
  field_simp
  ring

/-- The mean-value point on each shrinking half-interval rules out a negative
weighted defect, without requiring an endpoint value for the derivative. -/
private theorem weighted_defect_nonneg {n : ℕ} {φ : ℝ → ℝ}
    (hd : DifferentiableOn ℝ φ (Ioi 0)) (hp : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ r)
    (hdp : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ deriv φ r) (h0 : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hmono : MonotoneOn (fun r => r ^ n * ((n : ℝ) * φ r - r * deriv φ r)) (Ioi 0))
    {x : ℝ} (hx : 0 < x) : 0 ≤ x ^ n * ((n : ℝ) * φ x - x * deriv φ x) := by
  have ht : Tendsto (fun s => -(x ^ n * 2) * φ s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (-(x ^ n * 2))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hx] with s hs
  have hs2 := half_pos hs.1
  have hsub : Icc (s / 2) s ⊆ Ioi (0 : ℝ) := fun _ hz => hs2.trans_le hz.1
  have hd' := hd.mono hsub
  obtain ⟨y, hy, heq⟩ := exists_deriv_eq_slope φ (half_lt_self hs.1) hd'.continuousOn
    (hd'.mono Ioo_subset_Icc_self)
  have hy0 := hs2.trans hy.1
  have hyx := hy.2.trans hs.2
  have hb : y * deriv φ y ≤ 2 * φ s := by
    apply (mul_le_mul_of_nonneg_right hy.2.le (hdp y hy0)).trans
    have hh := (eq_div_iff (sub_pos.mpr (half_lt_self hs.1)).ne').mp heq
    linarith only [hh, hp _ hs2]
  calc
    -(x ^ n * 2) * φ s = -(x ^ n * (2 * φ s)) := by ring
    _ ≤ -(y ^ n * (2 * φ s)) := neg_le_neg (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hy0.le hyx.le n) (mul_nonneg (by norm_num) (hp s hs.1)))
    _ ≤ y ^ n * ((n : ℝ) * φ y - y * deriv φ y) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [hb, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hp y hy0)])
        (pow_nonneg hy0.le n)
    _ ≤ x ^ n * ((n : ℝ) * φ x - x * deriv φ x) := hmono hy0 hx hyx.le

private theorem weighted_defect_upper {n : ℕ} {φ B : ℝ → ℝ} {K : ℝ}
    (hp : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ φ r) (hdp : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ deriv φ r)
    (hmono : MonotoneOn φ (Ioi 0)) (h0 : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hB : ∀ r ∈ Ioi (0 : ℝ), B r ∈ Icc 0 K)
    (hd : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => s ^ n * ((n : ℝ) * φ s - s * deriv φ s))
        (r ^ n * r * φ r * B r) r)
    {x : ℝ} (hx : 0 < x) :
    x ^ n * ((n : ℝ) * φ x - x * deriv φ x) ≤ x ^ n * (K * x ^ 2 * φ x) := by
  let W := fun s => s ^ n * ((n : ℝ) * φ s - s * deriv φ s)
  have ht : Tendsto (fun s => x ^ n * (n * φ s) + x ^ n * (K * x ^ 2 * φ x))
      (𝓝[>] 0) (𝓝 (x ^ n * (K * x ^ 2 * φ x))) := by
    simpa only [mul_zero, zero_add] using
      ((h0.const_mul (n : ℝ)).const_mul (x ^ n)).add
        (tendsto_const_nhds (x := x ^ n * (K * x ^ 2 * φ x)))
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hx] with s hs
  have hs0 := hs.1
  have hW : W s ≤ x ^ n * (n * φ s) :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hs0.le (hdp s hs0)))
      (pow_nonneg hs0.le n)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hs0.le hs.2.le n) (mul_nonneg (Nat.cast_nonneg n) (hp s hs0)))
  obtain ⟨y, hy, heq⟩ := exists_hasDerivAt_eq_slope W
    (fun r => r ^ n * r * φ r * B r) hs.2
    (fun r hr => (hd r (hs0.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => hd r (hs0.trans hr.1))
  have hy0 := hs0.trans hy.1
  have hby := (hB y hy0).1
  have hpy := hp y hy0
  have hdiff : W x - W s ≤ x ^ n * (K * x ^ 2 * φ x) := by
    rw [← (eq_div_iff (sub_pos.mpr hs.2).ne').mp heq]
    calc
      y ^ n * y * φ y * B y * (x - s) ≤ x ^ n * x * φ x * K * x := by
        have hK := hby.trans (hB y hy0).2
        have hpx := hp x hx
        have hxs := sub_nonneg.mpr hs.2.le
        have hyx := hy.2.le
        have hcmp := hmono hy0 hx hyx
        have hBK := (hB y hy0).2
        have hsub := sub_le_self x hs0.le
        gcongr
      _ = x ^ n * (K * x ^ 2 * φ x) := by ring
  change W x ≤ _
  linarith only [hdiff, hW]

/-- At every degree, the first-order defect in the regular singular scalar
equation is nonnegative and at most quadratic relative to the profile. -/
theorem scalar_defect_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Ioi (0 : ℝ),
      (n : ℝ) * U.1 x - x * deriv U.1 x ∈ Icc 0 (K * x ^ 2 * U.1 x) := by
  obtain ⟨K, hK, hB⟩ := coefficient_bound hn hβ hU hmin
  have hd := weighted_defect_deriv hn hU hmin
  have hp : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ U.1 r := fun r hr => (hU.2.2.2.1 r hr).1
  have hφ := (RadialVariation.scalar_regularity_of_minimum hU hmin).1
  have hdp := RadialScalarTurn.scalar_deriv_nonneg_of_minimum hn hβ hU hmin
  have hm := RadialScalarTurn.scalar_monotone_of_minimum hn hβ hU hmin
  have h0 := hU.2.2.2.2.1
  have hmono : MonotoneOn (fun r => r ^ n * ((n : ℝ) * U.1 r - r * deriv U.1 r)) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    have hr0 : 0 < r := interior_subset hr
    rw [(hd r hr0).deriv]
    exact mul_nonneg (mul_nonneg (by positivity) (hp r hr0)) (hB r hr0).1
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hxn : 0 < x ^ n := pow_pos hx n
  exact ⟨(mul_nonneg_iff_of_pos_left hxn).mp
      (weighted_defect_nonneg (hφ.differentiableOn (by norm_num)) hp hdp h0 hmono hx),
    (mul_le_mul_iff_right₀ hxn).mp
      (weighted_defect_upper hp hdp hm h0 hB hd hx)⟩

end GiantVortex.RadialStatic
end
