module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
public import Mathlib.Analysis.Asymptotics.Lemmas
import GiantVortex.RadialStaticOriginFlux
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading Frobenius coefficient of the scalar profile for all positive degrees. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialStatic

private theorem quotient_deriv {n : ℕ} {φ : ℝ → ℝ} (hn : 1 ≤ n)
    (hd : DifferentiableOn ℝ φ (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r => φ r / r ^ n)
      (-((n : ℝ) * φ x - x * deriv φ x) / (x * x ^ n)) x := by
  convert (hd.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.fun_div
    ((hasDerivAt_id' x).pow n) (pow_ne_zero n hx.ne') using 1
  simp only [Pi.pow_apply, pow_sub₀ x hx.ne' hn, pow_one]
  field_simp
  ring

private theorem quotient_monotonicity {n : ℕ} {φ : ℝ → ℝ} {K : ℝ}
    (hn : 1 ≤ n) (hd : DifferentiableOn ℝ φ (Ioi 0))
    (hdef : ∀ x ∈ Ioi (0 : ℝ), (n : ℝ) * φ x - x * deriv φ x ∈ Icc 0 (K * x ^ 2 * φ x)) :
    ∃ ρ > 0, AntitoneOn (fun r => φ r / r ^ n) (Ioc 0 ρ) ∧
      MonotoneOn (fun r => (1 + K * r ^ 2) * (φ r / r ^ n)) (Ioc 0 ρ) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => K * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (hr.pow 2).const_mul K
  obtain ⟨ρ, hρ, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  have hq {x : ℝ} (hx : 0 < x) := quotient_deriv hn hd hx
  refine ⟨ρ, hρ, ?_, ?_⟩
  · apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 ρ)
      (fun r hr => (hq hr.1).continuousAt.continuousWithinAt)
      (fun r hr => (hq (interior_subset hr).1).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx0 := (interior_subset hx).1
    rw [(hq hx0).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hdef x hx0).1) (by positivity)
  · have hprod (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun r => (1 + K * r ^ 2) * (φ r / r ^ n))
          ((2 * (K * x ^ 2 * φ x) - (1 + K * x ^ 2) * ((n : ℝ) * φ x - x * deriv φ x)) /
            (x * x ^ n)) x := by
      convert ((hasDerivAt_const x (1 : ℝ)).fun_add
        (((hasDerivAt_id' x).pow 2).const_mul K)).fun_mul (hq hx) using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 ρ)
      (fun r hr => (hprod r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => (hprod r (interior_subset hr).1).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx0 := (interior_subset hx).1
    have hsmall : K * x ^ 2 < 1 := hb (interior_subset hx)
    rw [(hprod x hx0).deriv]
    exact div_nonneg (sub_nonneg.mpr (mul_le_mul (by linarith only [hsmall])
      (hdef x hx0).2 (hdef x hx0).1 (by norm_num))) (by positivity)

/-- The two comparison functions bound a common coefficient at every radius
in the interval. Positivity at its right endpoint suffices. -/
private theorem coefficient_sandwich {F : ℝ → ℝ} {K ρ : ℝ}
    (hK : 0 < K) (hρ : 0 < ρ) (hp : ∀ r ∈ Ioi (0 : ℝ), 0 < F r)
    (ha : AntitoneOn F (Ioc 0 ρ))
    (hm : MonotoneOn (fun r => (1 + K * r ^ 2) * F r) (Ioc 0 ρ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioc 0 ρ, F x ≤ c ∧ c ≤ (1 + K * x ^ 2) * F x := by
  let S := F '' Ioc 0 ρ
  have hupper (x : ℝ) (hx : x ∈ Ioc 0 ρ) : ∀ b ∈ S, b ≤ (1 + K * x ^ 2) * F x := by
    rintro _ ⟨y, hy, rfl⟩
    have hle (r : ℝ) (hr : 0 < r) : F r ≤ (1 + K * r ^ 2) * F r :=
      le_mul_of_one_le_left (hp r hr).le (le_add_of_nonneg_right (by positivity))
    rcases le_total x y with hxy | hyx
    · exact (ha hx hy hxy).trans (hle x hx.1)
    · exact (hle y hy.1).trans (hm hy hx hyx)
  have he : ρ ∈ Ioc 0 ρ := ⟨hρ, le_rfl⟩
  have hb : BddAbove S := ⟨_, hupper ρ he⟩
  have hmem : F ρ ∈ S := mem_image_of_mem _ he
  exact ⟨sSup S, (hp ρ hρ).trans_le (le_csSup hb hmem), fun x hx =>
    ⟨le_csSup hb (mem_image_of_mem _ hx), csSup_le ⟨_, hmem⟩ (hupper x hx)⟩⟩

private theorem scalar_remainder {φ : ℝ → ℝ} {n : ℕ} {K ρ c : ℝ}
    (hK : 0 < K) (hρ : 0 < ρ)
    (h : ∀ x ∈ Ioc 0 ρ, φ x / x ^ n ≤ c ∧ c ≤ (1 + K * x ^ 2) * (φ x / x ^ n)) :
    (fun r => φ r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2)) := by
  refine isBigO_iff.mpr ⟨K * c, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hρ] with x hx
  have hxn := pow_pos hx.1 n
  have hl := (div_le_iff₀ hxn).mp (h x hx).1
  have hu : c * x ^ n ≤ (1 + K * x ^ 2) * φ x := by
    have hs := (h x hx).2
    rw [← mul_div_assoc] at hs
    exact (le_div_iff₀ hxn).mp hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hl),
    abs_of_nonneg (pow_nonneg hx.1.le _), pow_add]
  calc
    -(φ x - c * x ^ n) ≤ K * x ^ 2 * φ x := by linarith only [hu]
    _ ≤ K * x ^ 2 * (c * x ^ n) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = K * c * (x ^ n * x ^ 2) := by ring

private theorem scalar_coefficient_unique {φ : ℝ → ℝ} {n : ℕ} {c d : ℝ}
    (hc : (fun r => φ r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2)))
    (hd : (fun r => φ r - d * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2))) :
    c = d := by
  have hl := ((hc.sub hd).trans_isLittleO
    ((isLittleO_pow_pow (𝕜 := ℝ) (by omega : n < n + 2)).mono nhdsWithin_le_nhds)).tendsto_div_nhds_zero
  have heq : (fun r : ℝ => ((φ r - c * r ^ n) - (φ r - d * r ^ n)) / r ^ n)
      =ᶠ[𝓝[>] 0] (fun _ => d - c) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    field_simp [ne_of_gt hr]
    ring
  have he : (0 : ℝ) = d - c := tendsto_nhds_unique hl (tendsto_const_nhds.congr' heq.symm)
  exact (sub_eq_zero.mp he.symm).symm

/-- The positive scalar profile has a unique positive leading coefficient
and an error two powers smaller at the origin. -/
theorem scalar_expansion_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hp : ∀ r ∈ Ioi (0 : ℝ), 0 < U.1 r) :
    ∃! c : ℝ, 0 < c ∧
      (fun r => U.1 r - c * r ^ n) =O[𝓝[>] 0] (fun r : ℝ => r ^ (n + 2)) := by
  obtain ⟨K, hK, hdef⟩ := scalar_defect_of_minimum hn hβ hU hmin
  have hφ := (RadialVariation.scalar_regularity_of_minimum hU hmin).1
  obtain ⟨ρ, hρ, ha, hm⟩ := quotient_monotonicity hn (hφ.differentiableOn (by norm_num)) hdef
  obtain ⟨c, hc, h⟩ := coefficient_sandwich hK hρ
    (F := fun r => U.1 r / r ^ n) (fun r hr => div_pos (hp r hr) (pow_pos hr n)) ha hm
  have he := scalar_remainder hK hρ h
  exact ⟨c, ⟨hc, he⟩, fun _ hd => scalar_coefficient_unique hd.2 he⟩

end GiantVortex.RadialStatic
end
