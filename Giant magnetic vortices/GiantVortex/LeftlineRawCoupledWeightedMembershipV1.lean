module

public import GiantVortex.LeftlineRawCoupledMomentsV1
public import GiantVortex.LeftlineMagneticWeightedBCFV1

/-! Raw magnetic membership is a conclusion from actual endpoint traces,
the actual magnetic equation and genuine source coefficient/weight data.
Neither boundedness nor weighted BCF membership is assumed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.RawCoupledWeightedMembership

open WeberActualModelKernel

theorem exists_raw_magnetic_weighted_bcf
    {Y C A : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C)
    (D h0 d r p p1 ξ ψ ψp : C(Iic (-Y), ℝ))
    (hD : ∀ x, 0 < D x) (h0pos : ∀ x, 0 < h0 x)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (hr0 : ∀ x, 0 ≤ r x)
    (hr : ∀ x, r x ≤ (C / |x.val|) * h0 x)
    (hdD : ∀ x, d x * D x = h0 x)
    (hp : ∀ x : Iic (-Y), p x = ∫ t : ℝ in Iic x.val, (x.val - t) * clamp h0 t)
    (hp1 : ∀ x : Iic (-Y), p1 x = ∫ t : ℝ in Iic x.val, clamp h0 t)
    (hψ : ∀ x, HasDerivWithinAt (clamp ψ) (ψp x) (Iic (-Y)) x.val)
    (hψp : ∀ x, HasDerivWithinAt (clamp ψp)
      (d x * ξ x + r x * ψ x) (Iic (-Y)) x.val)
    (hξlim : Tendsto (fun x : Iic (-Y) => ξ x / D x)
      (comap (fun x : Iic (-Y) => x.val) atBot) (𝓝 A))
    (hψlim : Tendsto ψ (comap (fun x : Iic (-Y) => x.val) atBot) (𝓝 (0 : ℝ)))
    (hψplim : Tendsto ψp (comap (fun x : Iic (-Y) => x.val) atBot) (𝓝 (0 : ℝ))) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      (∀ x, |ξ x / D x| ≤ M ∧ |ψ x| ≤ B) ∧
      ∃ H : C(Iic (-Y), ℝ),
        (∀ x, H x = d x * ξ x + r x * ψ x ∧ |H x| ≤ M * h0 x + B * r x) ∧
        IntegrableOn (clamp H) (Iic (-Y)) ∧
        IntegrableOn (fun t : ℝ => t * clamp H t) (Iic (-Y)) ∧
        (∀ x : Iic (-Y), ψp x = (∫ t : ℝ in Iic x.val, clamp H t) ∧
          ψ x = (∫ t : ℝ in Iic x.val, (x.val - t) * clamp H t)) ∧
        ∃ U V : Iic (-Y) →ᵇ ℝ,
          (∀ x, U x = ψ x / p x ∧ V x = ψp x / p1 x) ∧
          ‖U‖ ≤ M + C * B / Y ∧ ‖V‖ ≤ M + C * B / Y ∧
          (∀ x, |U x| + |V x| ≤ 2 * (M + C * B / Y)) ∧
          (∀ x, 0 < p x ∧ 0 < p1 x) := by
  obtain ⟨M, B, hM, hB, _U0, _V0, _hUV0, _hnU0, _hnV0, hbounds,
    H, hforce, hHi, htHi, hrep⟩ :=
    RawCoupledMoments.exists_raw_bounds_moments_and_green hY hC D h0 d r ξ ψ ψp
      hD h0pos hh0 hth0 hr0 hr hdD hψ hψp hξlim hψlim hψplim
  have hrawpos (t : ℝ) (ht : t ∈ Iic (-Y)) : 0 < clamp h0 t := by
    rw [clamp_apply h0 ht]
    exact h0pos ⟨t, ht⟩
  have hrawr0 (t : ℝ) (ht : t ∈ Iic (-Y)) : 0 ≤ clamp r t := by
    rw [clamp_apply r ht]
    exact hr0 ⟨t, ht⟩
  have hrawr (t : ℝ) (ht : t ∈ Iic (-Y)) :
      clamp r t ≤ (C / |t|) * clamp h0 t := by
    rw [clamp_apply r ht, clamp_apply h0 ht]
    exact hr ⟨t, ht⟩
  have hrawforce (t : ℝ) (ht : t ∈ Iic (-Y)) :
      |clamp H t| ≤ M * clamp h0 t + B * clamp r t := by
    rw [clamp_apply H ht, clamp_apply h0 ht, clamp_apply r ht]
    exact (hforce ⟨t, ht⟩).2
  obtain ⟨U, V, hUV, hnU, hnV, hsum, _hjets⟩ :=
    LeftlineMagneticWeightedBCFV1.exists_bcf_green_quotients
      (zero_lt_one.trans_le hY) hC hM hB hrawpos (clamp_continuous h0).continuousOn
      hh0 hth0 (clamp_continuous r).continuousOn (clamp_continuous H).continuousOn
      hrawr0 hrawr hrawforce
  refine ⟨M, B, hM, hB, hbounds, H, hforce, hHi, htHi, hrep,
    U, V, ?_, hnU, hnV, hsum, ?_⟩
  · intro x
    constructor
    · rw [(hUV x).1, hp x, (hrep x).2]
    · rw [(hUV x).2, hp1 x, (hrep x).1]
  · intro x
    rw [hp x, hp1 x]
    exact LeftlineMagneticWeightMembershipV1.green_weights_pos hrawpos hh0 hth0 x.val x.property

end GiantVortex.RawCoupledWeightedMembership

end
