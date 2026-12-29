module

public import GiantVortex.LeftlineCoupledModeNumericErrorsV1
public import GiantVortex.LeftlineCoupledModeConstructionV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Common error constants for the SAME actual coupled modes. The actual
constructor and CDF producers discharge all response and integrability
obligations before the numerical Gaussian/cubic estimates are consumed. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoupledModeErrorBounds

open WeberActualModelKernel PrivateGaussianMoments LeftlineDampedScalarRowV1 DampedMagneticGreen

/-- One positive pair of constants precedes every frequency, common ray
and actual profile. This constructs the actual modes and bounds those SAME
witnesses; no normalized-error, source coupled-state or response premise
is supplied. The chosen base slope is the actual D/E pair in the inputs. -/
theorem exists_common_actual_coupled_modes_with_errors
    {klo L B Up Up1 CD C Q δ : ℝ}
    (hklo : 0 < klo) (hL : 0 < L) (hB : 0 ≤ B)
    (hUp : 0 ≤ Up) (hUp1 : 0 ≤ Up1) (hCD : 0 ≤ CD)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ ce Ce : ℝ, ce = klo / 4 ∧ 0 < ce ∧ 0 < Ce ∧
      ∀ k ∈ Icc klo 2, ∀ Y : ℝ, ∀ hY : 1 ≤ Y,
      (max |4 * ((klo - 1) / 2)| |4 * (1 / 2 : ℝ)| + 2) / (2 * klo) ≤ Y ^ 2 →
      (max |2 * ((klo - 1) / 2) - 1| |2 * (1 / 2 : ℝ) - 1| + 2) / klo ≤ Y ^ 2 →
      ∀ D E V c dc r h0 p p1 q σ : C(Iic (-Y), ℝ),
      (∀ y, HasDerivWithinAt (clamp D) (E y) (Iic (-Y)) y.val) →
      (∀ y, HasDerivWithinAt (clamp E) (V y * D y) (Iic (-Y)) y.val) →
      (∀ y, HasDerivWithinAt (clamp p) (p1 y) (Iic (-Y)) y.val) →
      (∀ y, HasDerivWithinAt (clamp p1) (h0 y) (Iic (-Y)) y.val) →
      (∀ y, 0 < D y) → ∀ hppos : (∀ y, 0 < p y), (∀ y, 0 ≤ q y) → (∀ y, 0 ≤ h0 y) →
      (∀ y, q y * D y = c y * p y) →
      (∀ y, dc y * D y = h0 y) → (∀ y, σ y * h0 y = r y * p y) →
      IntegrableOn (clamp h0) (Iic (-Y)) →
      IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)) →
      (∀ y : Iic (-Y), p y = ∫ t : ℝ in Iic y.val, (y.val - t) * clamp h0 t) →
      (∀ y : Iic (-Y), p1 y = ∫ t : ℝ in Iic y.val, clamp h0 t) →
      (∀ y : Iic (-Y), L * density ((k - 1) / 2) (k / 2) (-y.val) ≤ D y) →
      (∀ y, |D y * c y * p y| ≤ B * density (4 * ((k - 1) / 2)) (2 * k) (-y.val)) →
      (∀ y : Iic (-Y), p y ≤ Up * density (k - 2) k (-y.val)) →
      (∀ y : Iic (-Y), p1 y ≤ Up1 * density (k - 1) k (-y.val)) →
      (∀ y : Iic (-Y), |E y / D y - (k * (-y.val) - ((k - 1) / 2) / (-y.val))| ≤ CD / (-y.val) ^ 3) →
      (∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C) →
      (∀ t : ℝ, t ≤ -Y → |clamp q t| ≤ Q * exp (-(2 * δ) * t ^ 2)) →
      ∀ Sop Hop Mop : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ),
      (∀ (F : Ici Y →ᵇ ℝ) (s : Ici Y), Sop F s =
        ∫ t : ℝ in Ici 0, dampedScalarRow D q δ s (projIci 0 t) * F (projIci Y (Y + t))) →
      (∀ (F : Ici Y →ᵇ ℝ) (s : Ici Y), Hop F s =
        ∫ t : ℝ in Ici 0, dampedMagneticRow hY h0 p hppos δ s (projIci 0 t) * F (projIci Y (Y + t))) →
      (∀ (F : Ici Y →ᵇ ℝ) (s : Ici Y), Mop F s =
        (clamp σ (-(s : ℝ)) * exp (δ * (s : ℝ) ^ 2)) * F s) →
      ‖Sop‖ ≤ (1 / 4 : ℝ) → ‖Mop‖ ≤ (1 / 4 : ℝ) →
      ∀ u : Ici Y →ᵇ ℝ, (∀ s, 0 ≤ u s) → ‖u‖ ≤ (4 / 3 : ℝ) →
      u = 1 + Hop ((Sop + Mop) u) →
      ∃ ξ ξp ψ ψp : C(Iic (-Y), ℝ),
        (∀ y, HasDerivWithinAt (clamp ξ) (ξp y) (Iic (-Y)) y.val ∧
          HasDerivWithinAt (clamp ψ) (ψp y) (Iic (-Y)) y.val ∧
          HasDerivWithinAt (clamp ξp) (V y * ξ y + c y * ψ y) (Iic (-Y)) y.val ∧
          HasDerivWithinAt (clamp ψp) (dc y * ξ y + r y * ψ y) (Iic (-Y)) y.val) ∧
        Tendsto (fun y : Iic (-Y) => ξ y / D y)
          (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) ∧
        Tendsto ψ (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
        Tendsto ψp (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
        (∀ y, D y ≤ ξ y ∧ 0 < ξ y) ∧
        (∀ y, ξ y / D y = 1 + exp (-δ * y.val ^ 2) * Sop u (projIci Y (-y.val)) ∧
          ψ y = p y * u (projIci Y (-y.val))) ∧
        (∀ y : Iic (-Y),
          |ψ y / ξ y| + |ψp y / ξ y| ≤ Ce * exp (-ce * y.val ^ 2) ∧
          |ξp y / ξ y - (k * (-y.val) - ((k - 1) / 2) / (-y.val))| ≤ Ce / (-y.val) ^ 3) := by
  obtain ⟨ce, Cm, hce, hcepos, hCm, hmag⟩ :=
    exists_common_normalized_magnetic_error_bound hklo hL hUp hUp1
  obtain ⟨Cs, hCs, hscalar⟩ := exists_common_scalar_cubic_error_bound hklo hL hB hCD
  refine ⟨ce, Cm + Cs, hce, hcepos, add_pos hCm hCs, ?_⟩
  intro k hk Y hY hcut1 hcut2 D E V c dc r h0 p p1 q σ hD hE hpjet hp1jet
    hDpos hppos hqpos hhpos hqD hdcD hfeedback hh0 hth0 hpform hp1form hLower hForce
    hpupper hp1upper hbase hK hqGaussian Sop Hop Mop hSop hHop hMop hSnorm hMnorm u hupos hunorm hu
  have ha : (k - 1) / 2 ∈ Icc ((klo - 1) / 2) (1 / 2 : ℝ) :=
    ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  obtain ⟨w, f, Sf, Sp, G, Gp, ξ, ξp, ψ, ψp, hw, hf, _hfi, _houter, _hSf,
    hGGp, hvalues, hjets, hmodeid, hξnorm, hψzero, hψpzero, hξpos, hlog⟩ :=
    CoupledModeConstruction.exists_actual_coupled_mode hklo hY hL hB hC hδ
      hcut1 hcut2 ha hk D E V c dc r h0 p p1 q σ hD hE hpjet hp1jet
      hDpos hppos hqpos hqD hdcD hfeedback hh0 hth0 hpform hp1form
      hLower hForce hK hqGaussian Sop Hop Mop hSop hHop hMop u hupos hu
  have hψform (y : Iic (-Y)) : ψ y = p y * u (projIci Y (-y.val)) := by
    rw [(hmodeid y).2, hw y]
  have hψpform (y : Iic (-Y)) : ψp y = p1 y + ∫ t : ℝ in Iic y.val,
      clamp h0 t * exp (-δ * t ^ 2) * ((Sop + Mop) u) (projIci Y (-t)) := by
    rw [(hvalues y).2.2.2, (hGGp y).2]
  have hmagCDF := actual_magnetic_cdf_bounds hδ h0 p p1 ψ ψp hhpos (fun y => (hppos y).le)
    hh0 hth0 Sop Mop hSnorm hMnorm u hunorm hp1form hψform hψpform
  have hfform (y : Iic (-Y)) : f y = c y * p y * u (projIci Y (-y.val)) := by
    rw [(hf y).2, hw y]
  have hscalarCDF := actual_scalar_cdf_bound hklo hY hL hB hcut1 hcut2 ha hk
    D c p f hLower hForce u hunorm hfform
  refine ⟨ξ, ξp, ψ, ψp, hjets, hξnorm, hψzero, hψpzero, hξpos,
    (fun y => ⟨(hmodeid y).1, hψform y⟩), ?_⟩
  intro y
  have hx : 1 ≤ -y.val := by have hy : y.val ≤ -Y := y.property; linarith only [hy, hY]
  have hxiLower : L * density ((k - 1) / 2) (k / 2) (-y.val) ≤ ξ y :=
    (hLower y).trans (hξpos y).1
  have hψbound : |ψ y| ≤ ((4 / 3 : ℝ) * Up) * density (k - 2) k (-y.val) := by
    have hb := ((hmagCDF.2.2.2 y).2.2.1).trans (mul_le_mul_of_nonneg_left (hpupper y) (by norm_num : (0 : ℝ) ≤ 4 / 3))
    simpa only [mul_assoc] using hb
  have hψpbound : |ψp y| ≤ ((5 / 3 : ℝ) * Up1) * density (k - 1) k (-y.val) := by
    have hb := ((hmagCDF.2.2.2 y).2.2.2).trans (mul_le_mul_of_nonneg_left (hp1upper y) (by norm_num : (0 : ℝ) ≤ 5 / 3))
    simpa only [mul_assoc] using hb
  have hm := hmag k hk (-y.val) hx (ξ y) (ψ y) (ψp y) hxiLower hψbound hψpbound
  have hs := hscalar k hk (-y.val) hx (D y) (ξ y)
    (∫ t : ℝ in Iic y.val, clamp D t * clamp f t) (E y / D y) (ξp y / ξ y)
    (hLower y) (hξpos y).1 (hscalarCDF.2.2 y) (hlog y) (hbase y)
  constructor
  · have he : Cm * exp (-ce * (-y.val) ^ 2) ≤ (Cm + Cs) * exp (-ce * y.val ^ 2) := by
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCs.le) (exp_pos _).le
    exact hm.trans he
  · exact hs.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hCm.le) (pow_nonneg (zero_le_one.trans hx) 3))

end GiantVortex.CoupledModeErrorBounds

end
