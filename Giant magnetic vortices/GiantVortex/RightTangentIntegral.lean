module

public import GiantVortex.RightTangentData
import GiantVortex.RightTailCanonicalSharpForcing
import GiantVortex.PlanarTailGreenJets
import GiantVortex.ScalarRightRayClassification
import GiantVortex.InterfaceJostGlobalModeFacts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two planar Volterra identities of Section 7 at the base point of
Lemma 8.5. Subtract the forward Green response on the closed ray. The faster
forcing leaves the terminal coefficient unchanged, so the scalar homogeneous
equation identifies the remainder, including at the cutoff. -/

public section
open Set Filter MeasureTheory GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

open RightTailCanonicalInput RightTailCanonicalSharpForcing

private theorem planar_row_of_limit {q ρ M L a : ℝ} {f F : ℝ → ℝ}
    (hq : 0 < q) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hf : ContDiff ℝ 2 f) (hF : ContinuousOn F (Ici L))
    (hode : ∀ t ∈ Ici L, deriv (deriv f) t = q ^ 2 * f t + F t)
    (hb : ∀ t ∈ Ici L, |F t| ≤ M * Real.exp (-(q + ρ) * t))
    (hl : Tendsto (fun t => Real.exp (q * t) * f t) atTop (𝓝 a))
    (ν : Fin 2) (y : ℝ) (hy : y ∈ Ici L) :
    row (kernel none q ν y) F y (f y - a * Real.exp (-q * y)) :=
  let w := fun x => ∫ t in Ici x, Real.sinh (q * (t - x)) / q * F t
  let v := fun x => ∫ t in Ici x, -Real.cosh (q * (t - x)) * F t
  let E := fun x => Real.exp (-q * x)
  have hj := ForwardTailGreen.planar_response_jets hq hρ hM hF hb
  have hgap := lt_add_of_pos_right q hρ
  have he := RightGreenResponse.right_response_bounds hq hgap hM hF hb
  have hw := InterfaceJostGlobalModeFacts.normalized_limit_of_bound w 0 q (q + ρ)
    (M / ((q + ρ) ^ 2 - q ^ 2)) L hgap (fun t ht => by
      simpa only [zero_mul, sub_zero, div_mul_eq_mul_div M] using (he t ht).2.2.1)
  have hquot : Tendsto (fun t => (f t - w t) / E t) atTop (𝓝 a) := by
    simpa only [E, neg_mul, Real.exp_neg, div_inv_eq_mul, mul_comm _ (Real.exp _),
      mul_sub, sub_zero] using hl.sub hw
  have hE (t : ℝ) : HasDerivAt E (E t * -q) t := by
    simpa only [E, mul_one] using ((hasDerivAt_id' t).const_mul (-q)).exp
  have hzero : Tendsto E atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))
  have hs := ScalarRightRayClassification.scale_eq_on_Ici_of_finite_ratio
    (fun _ => q ^ 2) (fun t => f t - w t) (fun t => deriv f t - v t)
    E (fun t => E t * -q)
    (fun t ht => (hf.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt.sub
      (hj t ht).2.2.1)
    (fun t ht =>
      (((hf.differentiable_deriv_two t).hasDerivAt.congr_deriv (hode t ht)).hasDerivWithinAt.sub
        (hj t ht).2.2.2).congr_deriv (by rw [add_sub_add_right_eq_sub, mul_sub]))
    (fun t _ => (hE t).hasDerivWithinAt)
    (fun t _ => ((hE t).mul_const (-q)).hasDerivWithinAt.congr_deriv (by ring))
    (fun t _ => Real.exp_pos _) hzero hquot y hy
  ⟨(hj y hy).1, sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hs.1).trans (add_comm _ _))⟩

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

private theorem source_at_interface {u : ExteriorC2Space β K} (hu : atInterface u)
    (t : Ici (K : ℝ)) :
    (source u t).1 = gaugeForcing β t ∧ (source u t).2 = defectForcing β t := by
  simp only [source, HalfLineC1.extend_coe, (hu t).1, (hu t).2.1,
    gaugeForcing, defectForcing, qGauge, qDefect, eta]
  constructor <;> ring

/-- With the two asymptotic coefficients, the CHMO tail satisfies the planar
integral equation of Lemma 8.5 at zero deviation on the whole closed ray. -/
theorem interface_volterra {g h : ℝ} {u : ExteriorC2Space β K}
    (hk : 1 ≤ (K : ℝ)) (hl : limits β g h) (hu : atInterface u) :
    volterra none (g, h) u u := by
  obtain ⟨ρ, hρ, hgap⟩ := exists_uniform_forcing_gap {β}
    (by rw [closure_singleton]; exact isCompact_singleton)
  obtain ⟨M, hM, hb⟩ := hgap 0
  have hb' (t : ℝ) (ht : t ∈ Ici (K : ℝ)) :=
    hb ⟨β, mem_singleton β⟩ t (hk.trans ht)
  have hg : EqOn (fun t => (source u t).1) (gaugeForcing β) (Ici (K : ℝ)) :=
    fun t ht => (source_at_interface hu ⟨t, ht⟩).1
  have he : EqOn (fun t => (source u t).2) (defectForcing β) (Ici (K : ℝ)) :=
    fun t ht => (source_at_interface hu ⟨t, ht⟩).2
  have hs := scalar_profiles_contDiff β
  have hc := forcing_contDiff β
  intro y
  rw [(hu y).1, (hu y).2.1]
  exact ⟨planar_row_of_limit (q := magneticRate) (Real.sqrt_pos.mpr (by norm_num)) hρ hM.le
    (hs.2.of_le (by norm_num)) (hc.1.continuous.continuousOn.congr hg)
    (fun t ht => by simpa only [hg ht] using (scalar_forcing_equations β t).1)
    (fun t ht => by simpa only [hg ht, iteratedDeriv_zero] using (hb' t ht).1)
    hl.1 1 y y.property,
    planar_row_of_limit (Real.sqrt_pos.mpr (mul_pos (by norm_num) β.property.1)) hρ hM.le
    (hs.1.of_le (by norm_num)) (hc.2.continuous.continuousOn.congr he)
    (fun t ht => by simpa only [he ht] using (scalar_forcing_equations β t).2)
    (fun t ht => by simpa only [he ht, iteratedDeriv_zero] using (hb' t ht).2)
    hl.2 0 y y.property⟩

end GiantVortex.RightTail
end
