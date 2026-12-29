module

public import GiantVortex.LeftlineRawCoupledWeightedMembershipV1
public import GiantVortex.LeftlineRawScalarFixedCutoffKernelV1
public import GiantVortex.LeftlineRawCoupledFixedPointRecoveryV1
public import GiantVortex.LeftlineRawCoupledProportionalityV1
public import GiantVortex.LeftlineRatioLimitTransportV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual raw source-tail completeness at the provided common cutoff.
No magnetic BCF, scalar affine identity, terminal flux or fixed-point equation
is a raw premise. The known source data and actual equations/traces PRODUCE
those objects before uniqueness. All four actual tail coordinates, including
both endpoint velocities, scale by every finite real amplitude, including0. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineRawSourceProportionalityV1

open WeberActualModelKernel PrivateGaussianMoments

/-- Natural source-tail data and an actual normalized mode identify every
raw tail solution satisfying exactly the finite scalar trace and the two
magnetic zero traces. Global Jacobi restriction supplies these true tail jets
in the final source caller; it is not an additional raw asymptotic class. -/
theorem raw_tail_positions_and_jets_proportional_of_actual_source_data
    {Y klo k L B Cr Q δ CK A : ℝ}
    (hY : 1 ≤ Y) (hklo : 0 < klo) (hk : k ∈ Icc klo 2)
    (hL : 0 < L) (hB : 0 ≤ B) (hCr : 0 ≤ Cr) (hδ : 0 < δ) (hCK : 0 ≤ CK)
    (hcut1 : (max |4 * ((klo - 1) / 2)| |4 * (1 / 2 : ℝ)| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * ((klo - 1) / 2) - 1| |2 * (1 / 2 : ℝ) - 1| + 2) / klo ≤ Y ^ 2)
    (D E V c dc r h0 p p1 q σ : C(Iic (-Y), ℝ))
    (hDjets : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp D) (E y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp E) (V y * D y) (Iic (-Y)) y.val)
    (hDnormal : Tendsto (fun y : Iic (-Y) => D y /
      (rpow |y.val| ((k - 1) / 2) * exp (-k * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)))
    (hDlower : ∀ y : Iic (-Y), L * density ((k - 1) / 2) (k / 2) (-y.val) ≤ D y)
    (hh0pos : ∀ y, 0 < h0 y) (hppos : ∀ y, 0 < p y)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (hrpos : ∀ y, 0 ≤ r y)
    (hrbound : ∀ y : Iic (-Y), r y ≤ (Cr / |y.val|) * h0 y)
    (hdcD : ∀ y, dc y * D y = h0 y)
    (hpGreen : ∀ y : Iic (-Y), p y = ∫ t : ℝ in Iic y.val, (y.val - t) * clamp h0 t)
    (hp1Green : ∀ y : Iic (-Y), p1 y = ∫ t : ℝ in Iic y.val, clamp h0 t)
    (hqD : ∀ y, q y * D y = c y * p y)
    (hσ : ∀ y, σ y * h0 y = r y * p y)
    (hDcp : ∀ y : Iic (-Y), |D y * c y * p y| ≤ B *
      density (4 * ((k - 1) / 2)) (2 * k) (-y.val))
    (hqGaussian : ∀ y : Iic (-Y), |q y| ≤ Q * exp (-(2 * δ) * y.val ^ 2))
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ CK)
    (H S M : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hHnorm : ‖H‖ ≤ (1 / 4 : ℝ)) (hSnorm : ‖S‖ ≤ (1 / 4 : ℝ))
    (hMnorm : ‖M‖ ≤ (1 / 4 : ℝ))
    (hSform : ∀ (F : Ici Y →ᵇ ℝ) (z : Ici Y), S F z = ∫ t : ℝ in Ici 0,
      LeftlineDampedScalarRowV1.dampedScalarRow D q δ z (projIci 0 t) * F (projIci Y (Y + t)))
    (hHform : ∀ (F : Ici Y →ᵇ ℝ) (z : Ici Y), H F z = ∫ t : ℝ in Ici 0,
      DampedMagneticGreen.dampedMagneticRow hY h0 p hppos δ z (projIci 0 t) * F (projIci Y (Y + t)))
    (hMform : ∀ (F : Ici Y →ᵇ ℝ) (z : Ici Y), M F z =
      (clamp σ (-z.val) * exp (δ * z.val ^ 2)) * F z)
    (u : Ici Y →ᵇ ℝ) (hu : u = 1 + H ((S + M) u))
    (ξone ξpone ψone ψpone : C(Iic (-Y), ℝ))
    (hξone : ∀ y : Iic (-Y), ξone y = D y *
      (1 + exp (-δ * y.val ^ 2) * S u (projIci Y (-y.val))))
    (hψone : ∀ y : Iic (-Y), ψone y = p y * u (projIci Y (-y.val)))
    (hξonejet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ξone) (ξpone y) (Iic (-Y)) y.val)
    (hψonejet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ψone) (ψpone y) (Iic (-Y)) y.val)
    (ξ ξp ψ ψp : C(Iic (-Y), ℝ))
    (hraw : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp ξ) (ξp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ψ) (ψp y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ξp) (V y * ξ y + c y * ψ y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp ψp) (dc y * ξ y + r y * ψ y) (Iic (-Y)) y.val)
    (hξnormal : Tendsto (fun y : Iic (-Y) => ξ y /
      (rpow |y.val| ((k - 1) / 2) * exp (-k * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 A))
    (hψzero : Tendsto ψ (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)))
    (hψpzero : Tendsto ψp (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ))) :
    ∀ y : Iic (-Y), ξ y = A * ξone y ∧ ψ y = A * ψone y ∧
      ξp y = A * ξpone y ∧ ψp y = A * ψpone y := by
  have hkpos : 0 < k := hklo.trans_le hk.1
  have hDpos : ∀ y : Iic (-Y), 0 < D y := by
    intro y
    have hy : y.val ≤ -Y := y.property
    have hx : 0 < -y.val := by linarith only [hy, hY]
    exact (mul_pos hL (density_pos _ _ hx)).trans_le (hDlower y)
  let Mref : Iic (-Y) → ℝ := fun y =>
    rpow |y.val| ((k - 1) / 2) * exp (-k * y.val ^ 2 / 2)
  have hMref : ∀ y, Mref y ≠ 0 := by
    intro y
    have hy : y.val ≤ -Y := y.property
    have hyneg : y.val < 0 := by linarith only [hy, hY]
    exact (mul_pos (rpow_pos_of_pos (abs_pos.mpr hyneg.ne) _) (exp_pos _)).ne'
  have hξD : Tendsto (fun y : Iic (-Y) => ξ y / D y)
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 A) :=
    LeftlineRatioLimitTransportV1.quotient_limit_of_common_reference
      (fun y => ξ y) (fun y => D y) Mref (fun y => (hDpos y).ne') hMref hξnormal hDnormal
  have hDzero : Tendsto (clamp D) atBot (𝓝 (0 : ℝ)) :=
    LeftlineRatioLimitTransportV1.profile_tendsto_zero_of_physical_normalization hkpos D hDnormal
  obtain ⟨Mr, Br, hMr, hBr, hBounds, Hraw, hHraw, hHrawL1, htHrawL1,
      hGreens, Uraw, Vraw, hUV, hUnorm, hVnorm, hSum, hPpos⟩ :=
    RawCoupledWeightedMembership.exists_raw_magnetic_weighted_bcf hY hCr
      D h0 dc r p p1 ξ ψ ψp hDpos hh0pos hh0 hth0 hrpos hrbound hdcD hpGreen hp1Green
      (fun y => (hraw y).2.1) (fun y => (hraw y).2.2.2) hξD hψzero hψpzero
  have hψU : ∀ y : Iic (-Y), ψ y = p y * Uraw y := by
    intro y
    rw [(hUV y).1]
    calc
      ψ y = p y * ψ y / p y := (mul_div_cancel_left₀ _ (hppos y).ne').symm
      _ = p y * (ψ y / p y) := by ring
  let flip : Ici Y → Iic (-Y) := fun z => ⟨-z.val, neg_le_neg z.property⟩
  have hflip : Continuous flip := continuous_subtype_val.neg.subtype_mk _
  let v : Ici Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => Uraw (flip z)) (Uraw.continuous.comp hflip) ‖Uraw‖
      (fun z => Uraw.norm_coe_le_norm (flip z))
  have hreflect : ∀ y : Iic (-Y), Uraw y = v
      ⟨-y.val, by change Y ≤ -y.val; simpa only [neg_neg] using neg_le_neg y.property⟩ := by
    intro y
    change Uraw y = Uraw (flip ⟨-y.val, _⟩)
    congr 1
    apply Subtype.ext
    simp only [flip, neg_neg]
  have hψV : ∀ y : Iic (-Y), ψ y = p y * v (projIci Y (-y.val)) := by
    intro y
    have hy : Y ≤ -y.val := by simpa only [neg_neg] using neg_le_neg y.property
    rw [hψU y, hreflect y, projIci_of_mem hy]
  have ha : (k - 1) / 2 ∈ Icc ((klo - 1) / 2) (1 / 2) := by
    constructor <;> linarith only [hk.1, hk.2]
  obtain ⟨_, hDfL1, hOuterL1, hgL1, hPgL1, hqL1, hKzero, hKernel, hReflected⟩ :=
    LeftlineRawScalarFixedCutoffRecoveryV1.raw_scalar_kernel_recovery_at_numeric_cutoff
      hklo hY hcut1 hcut2 ha hk hL hB hCK (mul_pos (by norm_num) hδ)
      D E V c p ψ ξ ξp q Uraw v hreflect hDjets hDzero
      (fun y => ⟨(hraw y).1, (hraw y).2.2.1⟩) hξD hψU hDlower hDcp hqD hqGaussian hK
  have hξS : ∀ y : Iic (-Y), ξ y / D y =
      A + exp (-δ * y.val ^ 2) * S v (projIci Y (-y.val)) := by
    intro y
    have hy : Y ≤ -y.val := by simpa only [neg_neg] using neg_le_neg y.property
    let z : Ici Y := ⟨-y.val, hy⟩
    have hproj : projIci Y (-y.val) = z := projIci_of_mem hy
    rw [hproj, hSform v z]
    simpa only [z, neg_neg, neg_sq] using (hReflected δ z).2
  have hrawGreen : ∀ y : Iic (-Y), ψ y = ∫ t : ℝ in Iic y.val, (y.val - t) *
      (clamp dc t * clamp ξ t + clamp r t * clamp ψ t) := by
    intro y
    rw [(hGreens y).2]
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    have htY : t ≤ -Y := le_trans ht y.property
    change (y.val - t) * clamp Hraw t =
      (y.val - t) * (clamp dc t * clamp ξ t + clamp r t * clamp ψ t)
    rw [clamp_apply Hraw htY, (hHraw ⟨t, htY⟩).1, clamp_apply dc htY,
      clamp_apply ξ htY, clamp_apply r htY, clamp_apply ψ htY]
  obtain ⟨_, _, _, _, _, _, hRawFixed⟩ :=
    LeftlineRawCoupledFixedPointRecoveryV1.raw_reflected_coupled_fixedPoint_of_actual_green_recovery
      hY hδ A D p h0 dc r σ ξ ψ hDpos hppos hh0 hth0 H S M hHform hMform
      v hψV hξS hdcD hσ hpGreen hrawGreen
  have hξoneRatio : ∀ y : Iic (-Y), ξone y / D y =
      1 + exp (-δ * y.val ^ 2) * S u (projIci Y (-y.val)) := by
    intro y
    rw [hξone y]
    exact mul_div_cancel_left₀ _ (hDpos y).ne'
  exact (LeftlineRawCoupledProportionalityV1.raw_coupled_positions_and_jets_proportional
    H S M hHnorm hSnorm hMnorm u v A hu hRawFixed D p ξ ξp ψ ψp ξone ξpone ψone ψpone
    hDpos hξS hξoneRatio hψV hψone
    (fun y => (hraw y).1) (fun y => (hraw y).2.1) hξonejet hψonejet).2

end GiantVortex.LeftlineRawSourceProportionalityV1

end
