module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.RadialSignedVariation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bogomolny completion on the full radial admissible class at critical coupling.
Use local absolute continuity on positive compact intervals and the actual
one-sided traces at zero and infinity. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.MainRadialBPS

private theorem integral_of_local_ac {f : ℝ → ℝ} {a b : ℝ}
    (hac : ∀ l r : ℝ, 0 < l → l ≤ r → AbsolutelyContinuousOnInterval f l r)
    (hi : IntegrableOn (deriv f) (Ioi 0))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b)) :
    (∫ x in Ioi (0 : ℝ), deriv f x) = b - a := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (hi.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
    (h0.const_sub b) ?_
  filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
  exact tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Ioi l (hi.mono_set (Ioi_subset_Ioi hl.le)) tendsto_id)
    (ht.sub_const _) ((eventually_ge_atTop l).mono fun r hr =>
      (hac l r hl hr).integral_deriv_eq_sub)

private noncomputable def density (k r φ a p q : ℝ) : ℝ :=
  k ^ 2 / (2 * r) * q ^ 2 + r * p ^ 2 + k ^ 2 / r * a ^ 2 * φ ^ 2 +
    1 / 2 * r * (1 - φ ^ 2) ^ 2

private theorem density_sub {r : ℝ} (hr : 0 < r) (k φ a p q : ℝ) :
    density k r φ a p q - k * (q * (φ ^ 2 - 1) + a * (2 * φ * p)) =
      r * (1 / 2 * (k / r * q - (φ ^ 2 - 1)) ^ 2 + (p - k / r * a * φ) ^ 2) := by
  unfold density
  field_simp
  ring

private theorem cross_le {r : ℝ} (hr : 0 < r) (k φ a p q : ℝ) :
    k * (q * (φ ^ 2 - 1) + a * (2 * φ * p)) ≤ density k r φ a p q :=
  sub_nonneg.mp ((density_sub hr k φ a p q).symm ▸
    mul_nonneg hr.le (add_nonneg
      (mul_nonneg (div_nonneg zero_le_one zero_le_two) (sq_nonneg _)) (sq_nonneg _)))

private theorem cross_bound {r : ℝ} (hr : 0 < r) (k φ a p q : ℝ) :
    ‖k * (q * (φ ^ 2 - 1) + a * (2 * φ * p))‖ ≤ density k r φ a p q := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_le.mp (by
    simpa only [density, neg_sq, neg_mul] using cross_le hr (-k) φ a p q), cross_le hr k φ a p q⟩

variable {n : ℕ} {U : (ℝ → ℝ) × (ℝ → ℝ)}

private noncomputable def boundary (n : ℕ) (U : (ℝ → ℝ) × (ℝ → ℝ)) : ℝ → ℝ :=
  fun r => (n : ℝ) * (U.2 r * (U.1 r ^ 2 - 1))

private theorem boundary_deriv (hU : RadialAdmissible n 1 U) :
    ∀ᵐ r ∂volume.restrict (Ioi 0), deriv (boundary n U) r =
      (n : ℝ) * (deriv U.2 r * (U.1 r ^ 2 - 1) + U.2 r * (2 * U.1 r * deriv U.1 r)) := by
  refine RadialVariation.ae_positive_of_ae_compact fun l u hl hlu => ?_
  filter_upwards [(hU.2.2.1 l u hl hlu).1.ae_differentiableAt,
    (hU.2.2.1 l u hl hlu).2.1.ae_differentiableAt] with r hφ ha hr
  rw [← uIcc_of_le hlu] at hr
  unfold boundary
  simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    (((ha hr).hasDerivAt.fun_mul (((hφ hr).hasDerivAt.pow 2).sub_const 1)).const_mul
      (n : ℝ)).deriv

private theorem boundary_integrable (hU : RadialAdmissible n 1 U) :
    IntegrableOn (deriv (boundary n U)) (Ioi 0) :=
  (RadialVariation.admissible_energy_integrable hU).mono'
    (measurable_deriv _).aestronglyMeasurable
    (((ae_restrict_mem measurableSet_Ioi).and (boundary_deriv hU)).mono fun r hr =>
      (congrArg norm hr.2).trans_le (cross_bound hr.1 (n : ℝ) (U.1 r) (U.2 r)
        (deriv U.1 r) (deriv U.2 r)))

private theorem boundary_ac (hU : RadialAdmissible n 1 U) (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) :
    AbsolutelyContinuousOnInterval (boundary n U) l r :=
  let hv := hU.2.2.1 l r hl hlr
  let hc (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ => c) l r :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  show AbsolutelyContinuousOnInterval
    (fun s => (n : ℝ) * (U.2 s * (U.1 s ^ 2 - 1))) l r from
      by simpa only [sq] using
        (hc (n : ℝ)).fun_mul (hv.2.1.fun_mul ((hv.1.fun_mul hv.1).fun_sub (hc 1)))

private theorem integral_boundary (hU : RadialAdmissible n 1 U) :
    (∫ x in Ioi (0 : ℝ), deriv (boundary n U) x) = (n : ℝ) :=
  let h0 : Tendsto (boundary n U) (𝓝[>] 0) (𝓝 (-(n : ℝ))) := by
    unfold boundary
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_sub, one_mul, mul_neg, mul_one] using
      (tendsto_const_nhds (x := (n : ℝ))).mul
        (hU.2.2.2.2.2.1.mul ((hU.2.2.2.2.1.pow 2).sub_const 1))
  let ht : Tendsto (boundary n U) atTop (𝓝 0) := by
    unfold boundary
    simpa only [zero_mul, mul_zero] using
      (tendsto_const_nhds (x := (n : ℝ))).mul
        (hU.2.2.2.2.2.2.2.1.mul ((hU.2.2.2.2.2.2.1.pow 2).sub_const 1))
  by simpa only [zero_sub, neg_neg] using
      integral_of_local_ac (boundary_ac hU) (boundary_integrable hU) h0 ht

theorem completion (hU : RadialAdmissible n 1 U) :
    let S := fun r : ℝ => r * (1 / 2 * ((n : ℝ) / r * deriv U.2 r - (U.1 r ^ 2 - 1)) ^ 2 +
      (deriv U.1 r - (n : ℝ) / r * U.2 r * U.1 r) ^ 2)
    IntegrableOn S (Ioi 0) ∧ radialEnergy n 1 U = (∫ r in Ioi (0 : ℝ), S r) + (n : ℝ) := by
  intro S
  let E := fun r => density n r (U.1 r) (U.2 r) (deriv U.1 r) (deriv U.2 r)
  have hid : (E - deriv (boundary n U)) =ᵐ[volume.restrict (Ioi 0)] S :=
    ((ae_restrict_mem measurableSet_Ioi).and (boundary_deriv hU)).mono fun r hr =>
      (congrArg (fun t => E r - t) hr.2).trans (density_sub hr.1 n (U.1 r) (U.2 r)
        (deriv U.1 r) (deriv U.2 r))
  have hi : IntegrableOn E (Ioi 0) := RadialVariation.admissible_energy_integrable hU
  exact ⟨(hi.sub (boundary_integrable hU)).congr hid,
    sub_eq_iff_eq_add.mp ((congrArg (fun t => (∫ r in Ioi (0 : ℝ), E r) - t)
      (integral_boundary hU).symm).trans
      ((integral_sub hi (boundary_integrable hU)).symm.trans (integral_congr_ae hid)))⟩

end GiantVortex.MainRadialBPS
end
