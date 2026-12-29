module

public import GiantVortex.PrivateRawRayQuotient
public import GiantVortex.WeberActualModelKernel
public import GiantVortex.LeftlineRawMagneticRecoveryV1
public import GiantVortex.LeftlineMagneticWeightMembershipV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Raw finite endpoint limits PRODUCE the unweighted bounds. Actual forcing
moments and the two actual magnetic Green identities are then conclusions,
before any weighted magnetic class is used. The finite scalar amplitude is
arbitrary and may be zero. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.RawCoupledMoments

open WeberActualModelKernel

theorem exists_raw_bounds_moments_and_green
    {Y C A : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C)
    (D h0 d r ξ ψ ψp : C(Iic (-Y), ℝ))
    (hD : ∀ x, 0 < D x) (h0pos : ∀ x, 0 < h0 x)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (hr0 : ∀ x, 0 ≤ r x)
    (hr : ∀ x, r x ≤ (C / |x.val|) * h0 x)
    (hdD : ∀ x, d x * D x = h0 x)
    (hψ : ∀ x, HasDerivWithinAt (clamp ψ) (ψp x) (Iic (-Y)) x.val)
    (hψp : ∀ x, HasDerivWithinAt (clamp ψp)
      (d x * ξ x + r x * ψ x) (Iic (-Y)) x.val)
    (hξlim : Tendsto (fun x : Iic (-Y) => ξ x / D x)
      (comap (fun x : Iic (-Y) => x.val) atBot) (𝓝 A))
    (hψlim : Tendsto ψ (comap (fun x : Iic (-Y) => x.val) atBot) (𝓝 (0 : ℝ)))
    (hψplim : Tendsto ψp (comap (fun x : Iic (-Y) => x.val) atBot) (𝓝 (0 : ℝ))) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∃ U0 V0 : Iic (-Y) →ᵇ ℝ,
        (∀ x, U0 x = ξ x / D x ∧ V0 x = ψ x) ∧
        ‖U0‖ ≤ M ∧ ‖V0‖ ≤ B ∧
        (∀ x, |ξ x / D x| ≤ M ∧ |ψ x| ≤ B) ∧
        ∃ H : C(Iic (-Y), ℝ),
          (∀ x, H x = d x * ξ x + r x * ψ x ∧ |H x| ≤ M * h0 x + B * r x) ∧
          IntegrableOn (clamp H) (Iic (-Y)) ∧
          IntegrableOn (fun t : ℝ => t * clamp H t) (Iic (-Y)) ∧
          ∀ x : Iic (-Y),
            ψp x = (∫ t : ℝ in Iic x.val, clamp H t) ∧
            ψ x = (∫ t : ℝ in Iic x.val, (x.val - t) * clamp H t) := by
  let quot : C(Iic (-Y), ℝ) :=
    ⟨fun x => ξ x / D x, ξ.continuous.div D.continuous (fun x => (hD x).ne')⟩
  obtain ⟨U0, hU0⟩ := PrivateRawRayQuotient.exists_bcf_of_finite_limit quot hξlim
  obtain ⟨V0, hV0⟩ := PrivateRawRayQuotient.exists_bcf_of_finite_limit ψ hψlim
  let M : ℝ := ‖U0‖
  let B : ℝ := ‖V0‖
  have hM : 0 ≤ M := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hbounds (x : Iic (-Y)) : |ξ x / D x| ≤ M ∧ |ψ x| ≤ B := by
    have hu := U0.norm_coe_le_norm x
    have hv := V0.norm_coe_le_norm x
    rw [hU0 x, Real.norm_eq_abs] at hu
    rw [hV0 x, Real.norm_eq_abs] at hv
    exact ⟨hu, hv⟩
  let H : C(Iic (-Y), ℝ) :=
    ⟨fun x => d x * ξ x + r x * ψ x,
      (d.continuous.mul ξ.continuous).add (r.continuous.mul ψ.continuous)⟩
  have hforce (x : Iic (-Y)) : |H x| ≤ M * h0 x + B * r x := by
    have he : d x * ξ x = (ξ x / D x) * h0 x := by
      rw [← hdD x]
      field_simp [(hD x).ne']
    change |d x * ξ x + r x * ψ x| ≤ _
    calc
      |d x * ξ x + r x * ψ x| ≤ |d x * ξ x| + |r x * ψ x| := abs_add_le _ _
      _ = |ξ x / D x| * h0 x + r x * |ψ x| := by
        rw [he, abs_mul, abs_of_pos (h0pos x), abs_mul, abs_of_nonneg (hr0 x)]
      _ ≤ M * h0 x + r x * B := add_le_add
        (mul_le_mul_of_nonneg_right (hbounds x).1 (h0pos x).le)
        (mul_le_mul_of_nonneg_left (hbounds x).2 (hr0 x))
      _ = M * h0 x + B * r x := by ring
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
    exact hforce ⟨t, ht⟩
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hmom := LeftlineMagneticWeightMembershipV1.coupling_and_forcing_moments
    hYpos hC hM hB hrawpos hh0 hth0
    (clamp_continuous r).continuousOn (clamp_continuous H).continuousOn
    hrawr0 hrawr hrawforce
  have hψambient : Tendsto (clamp ψ) atBot (𝓝 (0 : ℝ)) :=
    hψlim.comp (PrivateRawRayQuotient.clamp_tendsto_atBot (-Y))
  have hψpambient : Tendsto (clamp ψp) atBot (𝓝 (0 : ℝ)) :=
    hψplim.comp (PrivateRawRayQuotient.clamp_tendsto_atBot (-Y))
  have hjψ (t : ℝ) (ht : t ≤ -Y) :
      HasDerivWithinAt (clamp ψ) (clamp ψp t) (Iic (-Y)) t := by
    rw [clamp_apply ψp ht]
    exact hψ ⟨t, ht⟩
  have hjψp (t : ℝ) (ht : t ≤ -Y) :
      HasDerivWithinAt (clamp ψp) (clamp H t) (Iic (-Y)) t := by
    rw [clamp_apply H ht]
    exact hψp ⟨t, ht⟩
  have hrep := LeftlineRawMagneticRecoveryV1.raw_magnetic_eq_green
    hmom.2.2.1 hmom.2.2.2 hjψ hjψp hψambient hψpambient
  refine ⟨M, B, hM, hB, U0, V0, fun x => ⟨hU0 x, hV0 x⟩,
    le_rfl, le_rfl, hbounds, H, fun x => ⟨rfl, hforce x⟩,
    hmom.2.2.1, hmom.2.2.2, ?_⟩
  intro x
  have hrx := hrep x.val x.property
  rw [clamp_apply ψp x.property, clamp_apply ψ x.property] at hrx
  exact hrx

end GiantVortex.RawCoupledMoments

end
