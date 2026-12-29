module

public import GiantVortex.ScalarHalfLineWeightedBound
public import GiantVortex.GaussianMagneticHalfLine
public import GiantVortex.HalfLineGaussianDecay
public import GiantVortex.HalfLineWeightedJetConstruction
public import GiantVortex.HalfLineGaussianWeightPositivity

/-! Noncompact scalar forcing: convergence and weighted jet membership for a normalized frame. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.ScalarHalfLine
open ScalarReductionOfOrder

theorem integrable_model_mul_forcing {K c p A : ℝ} {d F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hpcut : p ≤ (c / 2) * K ^ 2)
    (hdc : ContinuousOn d (Ici K)) (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, d x / d K ≤ Real.exp (-(2 * c) * (x ^ 2 - K ^ 2)))
    (hFc : ContinuousOn F (Ici K))
    (hF : ∀ s ∈ Ici K,
      |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) :
    IntegrableOn (fun s => d s * F s) (Ici K) := by
  refine (GaussianHalfLine.forcing_integrable_and_first_moment hc hK hpcut hFc hF).1.bdd_mul (c := 1)
    (hdc.aestronglyMeasurable measurableSet_Ici)
    (ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_))
  have he : Real.exp (-(2 * c) * (x ^ 2 - K ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans hK) hx 2)))
  simpa only [Real.norm_eq_abs, abs_of_pos (hpos x hx), hdK, div_one] using (hratio x hx).trans he

/-- The literal split response is a weighted C¹ jet, solves the forced equation,
and has both zero limits. All improper integrability is derived here. -/
theorem exists_scalar_response_jet {K c p B A : ℝ} {V d dp F : ℝ → ℝ}
    (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hpcut : p ≤ (c / 2) * K ^ 2)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (V x * d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x)
    (hratio : ∀ x ∈ Ici K, ∀ s ∈ Ici x,
      d s / d x ≤ Real.exp (-(2 * c) * (s ^ 2 - x ^ 2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B * (1 + x) * d x)
    (hFc : ContinuousOn F (Ici K))
    (hF : ∀ s ∈ Ici K,
      |F s| ≤ A * ((1 + s) ^ (p + 1) * Real.exp (-c * (s ^ 2 - K ^ 2)))) :
    let u := response d (companion d K) F K
    let v := responseJet d dp (companion d K) (companionJet d dp K) F K
    let C := 8 * (1 / (2 * c) + B / (2 * c) + (B / (2 * c) + 1)) / c
    ∃ z : HalfLineC1.Jet K (HalfLineGaussian.weight (by linarith only [hK]) c p)
        (HalfLineGaussian.derivativeWeight (by linarith only [hK]) c p),
      (∀ x : Ici K, HalfLineC1.value z x = u x ∧ HalfLineC1.velocity z x = v x) ∧
      ‖z‖ ≤ (C / K) * A ∧ u K = 0 ∧
      (∀ x ∈ Ici K, HasDerivWithinAt u (v x) (Ici K) x ∧
        HasDerivWithinAt v (V x * u x + F x) (Ici K) x) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  have hi := integrable_model_mul_forcing hK hc hpcut
    (fun x hx => (hd x hx).continuousWithinAt) hdK hpos (hratio K le_rfl) hFc hF
  have hell := companion_jets hd hdp (fun x hx => (hpos x hx).ne')
  have hu := fun x (hx : x ∈ Ici K) => hasDerivWithinAt_response hd (fun y hy => (hell y hy).1) hFc hi hx
  have hv := fun x (hx : x ∈ Ici K) => hasDerivWithinAt_responseJet hd hdp
    (fun y hy => (hell y hy).1) (fun y hy => (hell y hy).2)
    (fun y hy => companion_wronskian d dp K (hpos y hy).ne') hFc hi hx
  have hb := response_weighted_bounds hK hc hp
    (hpcut.trans (by nlinarith only [mul_nonneg hc.le (sq_nonneg K)])) hB hA
    hd hpos hratio hjet hFc hi (fun x hx => (hF x hx).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨z, hz, hn⟩ := HalfLineC1.exists_jet_of_bounds
    (HalfLineGaussian.weight_pos (by linarith only [hK]) c p)
    (HalfLineGaussian.derivativeWeight_pos (by linarith only [hK]) c p)
    (by positivity) (by positivity) hu (fun x hx => (hv x hx).continuousWithinAt)
    (fun x => (hb x x.property).1) (fun x => (hb x x.property).2)
  refine ⟨z, hz, hn.trans_eq (by ring), response_left (companion_left d K),
    fun x hx => ⟨hu x hx, hv x hx⟩,
    HalfLineGaussian.tendsto_zero_of_bound hc hp (fun x hx => (hb x hx).1), ?_⟩
  apply HalfLineGaussian.tendsto_zero_of_bound hc (add_nonneg hp zero_le_one)
    (K := K) (A := 4 * (1 / (2 * c) + B / (2 * c) + (B / (2 * c) + 1)) / c / K * A)
  exact fun x hx => (hb x hx).2.trans_eq (by rw [Real.rpow_add_one
    (show 1 + x ≠ 0 from (add_pos_of_pos_of_nonneg zero_lt_one
      ((zero_le_one.trans hK).trans hx)).ne')]; ring)

end GiantVortex.ScalarHalfLine
end
