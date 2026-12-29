module

public import GiantVortex.LeftlineCoupledScalarResponseV1
public import GiantVortex.LeftlineDampedMagneticResponseJetsV1
public import GiantVortex.LeftlineCoupledStateAlgebraV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual fixed-point-to-ODE construction on one fixed closed ray. Scalar
and magnetic responses are produced before the four coupled jets and
normalizations; no coupled state, response or derivative is an input. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoupledModeConstruction

open WeberActualModelKernel PrivateGaussianMoments LeftlineDampedScalarRowV1 DampedMagneticGreen

/-- The actual positive BCF fixed point and natural source data produce the
literal normalized coupled mode, all four within-ray ODE jets, both magnetic
zero traces, positivity and an exact scalar logarithmic-derivative identity. -/
theorem exists_actual_coupled_mode
    {alo ahi klo khi a k Y L B C Q δ : ℝ}
    (hklo : 0 < klo) (hY : 1 ≤ Y) (hL : 0 < L) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hcut1 : (max |4 * alo| |4 * ahi| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * alo - 1| |2 * ahi - 1| + 2) / klo ≤ Y ^ 2)
    (ha : a ∈ Icc alo ahi) (hk : k ∈ Icc klo khi)
    (D E V c dc r h0 p p1 q σ : C(Iic (-Y), ℝ))
    (hD : ∀ y, HasDerivWithinAt (clamp D) (E y) (Iic (-Y)) y.val)
    (hE : ∀ y, HasDerivWithinAt (clamp E) (V y * D y) (Iic (-Y)) y.val)
    (hpjet : ∀ y, HasDerivWithinAt (clamp p) (p1 y) (Iic (-Y)) y.val)
    (hp1jet : ∀ y, HasDerivWithinAt (clamp p1) (h0 y) (Iic (-Y)) y.val)
    (hDpos : ∀ y, 0 < D y) (hppos : ∀ y, 0 < p y) (hqpos : ∀ y, 0 ≤ q y)
    (hqD : ∀ y, q y * D y = c y * p y)
    (hdcD : ∀ y, dc y * D y = h0 y) (hfeedback : ∀ y, σ y * h0 y = r y * p y)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (hpform : ∀ y : Iic (-Y), p y = ∫ t : ℝ in Iic y.val, (y.val - t) * clamp h0 t)
    (hp1form : ∀ y : Iic (-Y), p1 y = ∫ t : ℝ in Iic y.val, clamp h0 t)
    (hLower : ∀ y : Iic (-Y), L * density a (k / 2) (-y.val) ≤ D y)
    (hForce : ∀ y, |D y * c y * p y| ≤ B * density (4 * a) (2 * k) (-y.val))
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ C)
    (hqGaussian : ∀ t : ℝ, t ≤ -Y → |clamp q t| ≤ Q * exp (-(2 * δ) * t ^ 2))
    (Sop Hop Mop : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hSop : ∀ (F : Ici Y →ᵇ ℝ) (s : Ici Y), Sop F s =
      ∫ t : ℝ in Ici 0, dampedScalarRow D q δ s (projIci 0 t) * F (projIci Y (Y + t)))
    (hHop : ∀ (F : Ici Y →ᵇ ℝ) (s : Ici Y), Hop F s =
      ∫ t : ℝ in Ici 0, dampedMagneticRow hY h0 p hppos δ s (projIci 0 t) * F (projIci Y (Y + t)))
    (hMop : ∀ (F : Ici Y →ᵇ ℝ) (s : Ici Y), Mop F s =
      (clamp σ (-(s : ℝ)) * exp (δ * (s : ℝ) ^ 2)) * F s)
    (u : Ici Y →ᵇ ℝ) (hupos : ∀ s, 0 ≤ u s)
    (hu : u = 1 + Hop ((Sop + Mop) u)) :
    ∃ w : Iic (-Y) →ᵇ ℝ, ∃ f Sf Sp G Gp ξ ξp ψ ψp : C(Iic (-Y), ℝ),
      (∀ y : Iic (-Y), w y = u (projIci Y (-y.val))) ∧
      (∀ y, f y = D y * q y * w y ∧ f y = c y * p y * w y) ∧
      IntegrableOn (fun t : ℝ => clamp D t * clamp f t) (Iic (-Y)) ∧
      IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
        ∫ t : ℝ in Iic s, clamp D t * clamp f t) (Iic (-Y)) ∧
      (∀ y : Iic (-Y),
        Sf y = D y * (∫ s : ℝ in Iic y.val, (clamp D s ^ 2)⁻¹ *
          ∫ t : ℝ in Iic s, clamp D t * clamp f t) ∧
        Sp y = E y * (∫ s : ℝ in Iic y.val, (clamp D s ^ 2)⁻¹ *
          ∫ t : ℝ in Iic s, clamp D t * clamp f t) +
            (∫ t : ℝ in Iic y.val, clamp D t * clamp f t) / D y) ∧
      (∀ y : Iic (-Y),
        G y = (∫ t : ℝ in Iic y.val, (y.val - t) *
          (clamp h0 t * exp (-δ * t ^ 2) * ((Sop + Mop) u) (projIci Y (-t)))) ∧
        Gp y = (∫ t : ℝ in Iic y.val,
          clamp h0 t * exp (-δ * t ^ 2) * ((Sop + Mop) u) (projIci Y (-t)))) ∧
      (∀ y, ξ y = D y + Sf y ∧ ξp y = E y + Sp y ∧ ψ y = p y + G y ∧ ψp y = p1 y + Gp y) ∧
      (∀ y, HasDerivWithinAt (clamp ξ) (ξp y) (Iic (-Y)) y.val ∧
        HasDerivWithinAt (clamp ψ) (ψp y) (Iic (-Y)) y.val ∧
        HasDerivWithinAt (clamp ξp) (V y * ξ y + c y * ψ y) (Iic (-Y)) y.val ∧
        HasDerivWithinAt (clamp ψp) (dc y * ξ y + r y * ψ y) (Iic (-Y)) y.val) ∧
      (∀ y, ξ y / D y = 1 + exp (-δ * y.val ^ 2) * Sop u (projIci Y (-y.val)) ∧ ψ y = p y * w y) ∧
      Tendsto (fun y : Iic (-Y) => ξ y / D y)
        (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) ∧
      Tendsto ψ (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
      Tendsto ψp (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
      (∀ y, D y ≤ ξ y ∧ 0 < ξ y) ∧
      (∀ y, ξp y / ξ y - E y / D y =
        (∫ t : ℝ in Iic y.val, clamp D t * clamp f t) / (D y * ξ y)) := by
  obtain ⟨w, f, Sf, Sp, hw, _hwnorm, hf, hfi, houter, hSf, hSjets, hSzero, hSfpos, hSid⟩ :=
    exists_actual_coupled_scalar_response hklo hY hL hB hC hδ hcut1 hcut2 ha hk
      D E V c p q hD hE hDpos hqpos hqD hLower hForce hK hqGaussian Sop hSop u hupos
  let F : Ici Y →ᵇ ℝ := (Sop + Mop) u
  obtain ⟨G, Gp, hGzero, hGpzero, hG⟩ :=
    DampedMagneticResponse.exists_actual_magnetic_response_jets hY hδ h0 p hppos hh0 hth0 F
  have hproj (y : Iic (-Y)) : -(projIci Y (-y.val) : ℝ) = y.val := by
    have hy : Y ≤ -y.val := by simpa only [neg_neg] using neg_le_neg y.property
    change -max Y (-y.val) = y.val
    rw [max_eq_right hy, neg_neg]
  let g : C(Iic (-Y), ℝ) := ⟨fun y => h0 y * exp (-δ * y.val ^ 2) * F (projIci Y (-y.val)),
    (h0.continuous.mul ((continuous_const.mul (continuous_subtype_val.pow 2)).rexp)).mul
      (F.continuous.comp ((continuous_const.max continuous_subtype_val.neg).subtype_mk
        (fun y => le_max_left Y (-y.val))))⟩
  have hGnorm (y : Iic (-Y)) : G y / p y = Hop F (projIci Y (-y.val)) := by
    rw [hHop F (projIci Y (-y.val))]
    exact (hG y).2.2.2.2
  have huw (y : Iic (-Y)) : w y = 1 + Hop F (projIci Y (-y.val)) := by
    rw [hw y]
    exact congrArg (fun v : Ici Y →ᵇ ℝ => v (projIci Y (-y.val))) hu
  have hF (y : Iic (-Y)) : F (projIci Y (-y.val)) =
      Sop u (projIci Y (-y.val)) +
        (σ y * exp (δ * y.val ^ 2)) * w y := by
    change Sop u (projIci Y (-y.val)) + Mop u (projIci Y (-y.val)) = _
    rw [hMop u (projIci Y (-y.val)), hproj y, clamp_apply σ y.property, ← hw y]
    have hy : Y ≤ -y.val := by simpa only [neg_neg] using neg_le_neg y.property
    have hv : (projIci Y (-y.val) : ℝ) = -y.val := max_eq_right hy
    rw [hv, neg_sq]
  have hη (y : Iic (-Y)) : exp (-δ * y.val ^ 2) * exp (δ * y.val ^ 2) = 1 := by
    rw [← exp_add]
    have he : -δ * y.val ^ 2 + δ * y.val ^ 2 = 0 := by ring
    rw [he, exp_zero]
  have hback (y : Iic (-Y)) : h0 y * exp (-δ * y.val ^ 2) *
      (σ y * exp (δ * y.val ^ 2)) = r y * p y := by
    calc
      _ = (σ y * h0 y) * (exp (-δ * y.val ^ 2) * exp (δ * y.val ^ 2)) := by ring
      _ = _ := by rw [hfeedback y, hη y, mul_one]
  have hident (y : Iic (-Y)) : p y + G y = p y * w y ∧
      g y = dc y * Sf y + r y * (p y + G y) := by
    have hi := LeftlineCoupledStateAlgebraV1.coupled_forcing_identity
      (hDpos y).ne' (hppos y).ne' (hdcD y).symm (hSid y) (hGnorm y) (huw y) (hback y)
    refine ⟨hi.1, ?_⟩
    change h0 y * exp (-δ * y.val ^ 2) * F (projIci Y (-y.val)) = _
    rw [hF y]
    exact hi.2
  have hfcoupled (y : Iic (-Y)) : f y = c y * (p y + G y) := by
    rw [(hf y).2, (hident y).1]
    ring
  have hGjet (y : Iic (-Y)) : HasDerivWithinAt (clamp G) (Gp y) (Iic (-Y)) y.val :=
    (hG y).2.2.1
  have hGpjet (y : Iic (-Y)) : HasDerivWithinAt (clamp Gp) (g y) (Iic (-Y)) y.val := by
    have ht := (hG y).2.2.2.1
    change HasDerivWithinAt (clamp Gp)
      (h0 y * exp (-δ * y.val ^ 2) * F (projIci Y (-y.val))) (Iic (-Y)) y.val
    simpa only [clamp_apply h0 y.property] using ht
  obtain ⟨ξ, ξp, ψ, ψp, hvalues, hjets⟩ :=
    LeftlineCoupledStateAlgebraV1.exists_coupled_state_of_actual_response_jets
      D E Sf Sp p p1 G Gp V c dc r h0 f g hD hE (fun y => (hSjets y).1)
      (fun y => (hSjets y).2) hpjet hp1jet hGjet hGpjet hfcoupled
      (fun y => (hdcD y).symm) (fun y => (hident y).2)
  have hξpos (y : Iic (-Y)) : D y ≤ ξ y ∧ 0 < ξ y := by
    rw [(hvalues y).1]
    exact ⟨le_add_of_nonneg_right (hSfpos y), (hDpos y).trans_le (le_add_of_nonneg_right (hSfpos y))⟩
  have hratio (y : Iic (-Y)) : ξ y / D y = 1 + Sf y / D y := by
    rw [(hvalues y).1, add_div, div_self (hDpos y).ne']
  have hξzero : Tendsto (fun y : Iic (-Y) => ξ y / D y)
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : Iic (-Y) => (1 : ℝ))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 1)).add hSzero
    simpa only [add_zero, ← hratio] using ht
  have hpzero : Tendsto p (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) := by
    have ht := (LeftlineMagneticGreenCompanion.green_tendsto_zero hh0 hth0).comp
      (tendsto_comap : Tendsto (fun y : Iic (-Y) => y.val)
        (comap (fun y : Iic (-Y) => y.val) atBot) atBot)
    exact ht.congr (fun y => (hpform y).symm)
  have hp1zero : Tendsto p1 (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) := by
    have ht := (LeftlineMagneticGreenCompanion.cumulative_tendsto_zero hh0).comp
      (tendsto_comap : Tendsto (fun y : Iic (-Y) => y.val)
        (comap (fun y : Iic (-Y) => y.val) atBot) atBot)
    exact ht.congr (fun y => (hp1form y).symm)
  have hψzero : Tendsto ψ (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) := by
    have ht := hpzero.add hGzero
    simpa only [add_zero] using ht.congr (fun y => (hvalues y).2.2.1.symm)
  have hψpzero : Tendsto ψp (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) := by
    have ht := hp1zero.add hGpzero
    simpa only [add_zero] using ht.congr (fun y => (hvalues y).2.2.2.symm)
  refine ⟨w, f, Sf, Sp, G, Gp, ξ, ξp, ψ, ψp, hw, hf, hfi, houter, hSf,
    (fun y => ⟨(hG y).1, (hG y).2.1⟩), hvalues, hjets, ?_, hξzero, hψzero, hψpzero, hξpos, ?_⟩
  · intro y
    exact ⟨by rw [hratio y, hSid y], by rw [(hvalues y).2.2.1]; exact (hident y).1⟩
  · intro y
    have hcross : ξp y * D y - E y * ξ y =
        (∫ t : ℝ in Iic y.val, clamp D t * clamp f t) := by
      rw [(hvalues y).2.1, (hvalues y).1, (hSf y).1, (hSf y).2]
      field_simp [(hDpos y).ne']
      ring
    calc
      ξp y / ξ y - E y / D y = (ξp y * D y - E y * ξ y) / (D y * ξ y) := by
        field_simp [(hDpos y).ne', (hξpos y).2.ne']
      _ = _ := by rw [hcross]

end GiantVortex.CoupledModeConstruction

end
