module

public import GiantVortex.RightComparisonNorm
public import GiantVortex.RightComparisonSmall
import GiantVortex.ExteriorBesselPolynomialDifferences
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted source difference uses the gap at the point of evaluation.
Transport from K gives a factor 1/(R+K) before applying the Green map. -/

public section
open Set GiantVortex.PairedHalfLineC2
open scoped BoundedContinuousFunction
namespace GiantVortex.RightTail
open ExteriorPolynomial

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {R ρ B c : ℝ}

theorem source_weighted_pointwise (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hg : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R) {S : ExteriorC2Space β K → Forcing K} (hs : scaled ρ S)
    (u v : ExteriorC2Space β K) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (t : Ici (K : ℝ)) :
    let D := (34*B + 21*B^2) * (wNorm R (u-v) * weight R K t) * Real.exp (-(3*ρ)*(t : ℝ))
    ‖(S u - S v).1 t‖ ≤ D ∧ ‖(S u - S v).2 t‖ ≤ D := by
  obtain ⟨gx,hx⟩ := scaled_fields_le_norm u 0 t
  obtain ⟨gu,hy⟩ := scaled_fields_le_norm v 0 t
  have hw := sizeAt_le hK hR (u-v) 0 t
  rw [sizeAt, (exterior_fields_sub u v 0 t).1, (exterior_fields_sub u v 0 t).2] at hw
  have dx := (le_add_of_nonneg_right (by positivity)).trans hw
  have dh := (le_add_of_nonneg_left (by positivity)).trans hw
  rw [← Real.abs_exp (Real.sqrt 2 * (t : ℝ)), ← abs_mul] at dx
  rw [← Real.abs_exp (Real.sqrt (2 * (β : ℝ)) * (t : ℝ)), ← abs_mul] at dh
  have hn := (abs_nonneg _).trans dx
  have ht := K.property.le.trans t.property
  have h₁ := magnetic_difference_of_scaled (gx.trans hu) (hx.trans hu) (hy.trans hv)
    dx dh hρ hg ht le_rfl
  have h₂ := scalar_difference_of_scaled (gx.trans hu) (gu.trans hv) (hx.trans hu) (hy.trans hv)
    dx dh β.property.1.le β.property.2.le hρ hg ht le_rfl
  dsimp only
  constructor
  · rw [Prod.fst_sub, BoundedContinuousFunction.sub_apply, (hs u t).1, (hs v t).1,
      ← mul_sub, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact h₁.trans (by gcongr <;> norm_num)
  · rw [Prod.snd_sub, BoundedContinuousFunction.sub_apply, (hs u t).2, (hs v t).2,
      ← mul_sub, Real.norm_eq_abs, abs_mul, Real.abs_exp, neg_sub_neg, abs_sub_comm]
    exact h₂.trans (by gcongr <;> norm_num)

theorem source_weighted (hρ : 0 < ρ) (hB : 0 ≤ B) (hc : 0 < c)
    (hg : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R)
    (hsmall : c * ((34*B + 21*B^2) * ((1+1/ρ) * Real.exp (-(2*ρ)*(K:ℝ)))) ≤ 1/32)
    {S : ExteriorC2Space β K → Forcing K} (hs : scaled ρ S)
    (u v : ExteriorC2Space β K) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    c * (R+(K:ℝ)) * ‖S u-S v‖ ≤ wNorm R (u-v) / 32 := by
  let D := wNorm R (u-v)
  have hD : 0 ≤ D := wNorm_nonneg hK hR _
  have hp : 0 < c * (R+(K:ℝ)) := mul_pos hc (add_pos (zero_lt_one.trans_le hR) K.property)
  have ha : 0 ≤ D / 32 / (c * (R+(K:ℝ))) := by positivity
  have bound (t : Ici (K : ℝ)) :
      (34*B + 21*B^2) * (D * weight R K t) * Real.exp (-(3*ρ)*(t : ℝ)) ≤
      D / 32 / (c * (R+(K:ℝ))) := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ = c * (34*B + 21*B^2) * D *
          ((R+(K:ℝ)) * weight R K t * Real.exp (-(3*ρ)*(t : ℝ))) := by ring
      _ ≤ c * (34*B + 21*B^2) * D *
          ((1+1/ρ) * Real.exp (-(2*ρ)*(K:ℝ))) :=
        mul_le_mul_of_nonneg_left (transport_decay hρ hK hR t.property) (by positivity)
      _ ≤ D / 32 := by linarith only [mul_le_mul_of_nonneg_right hsmall hD]
  rw [mul_comm, ← le_div_iff₀ hp, Prod.norm_def]
  have H := source_weighted_pointwise hρ hB hg hK hR hs u v hu hv
  exact max_le ((BoundedContinuousFunction.norm_le ha).mpr fun t => (H t).1.trans (bound t))
    ((BoundedContinuousFunction.norm_le ha).mpr fun t => (H t).2.trans (bound t))

end GiantVortex.RightTail
end
