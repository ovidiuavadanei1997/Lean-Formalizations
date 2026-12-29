module

public import GiantVortex.RightTangentData
import GiantVortex.InterfaceJostGlobalModeFacts
import GiantVortex.PairedHalfLineC2Construction
import GiantVortex.PlanarTailGreenJets
import Mathlib.Tactic.Ring

/-! The two differentiated planar Volterra rows in Lemma 8.5.
The faster forcing gives the terminal coefficients. The Green derivatives
and uniqueness of the closed-ray jets give both second-order equations. -/

public section
open Set Filter MeasureTheory GiantVortex.PairedHalfLineC2
open scoped BoundedContinuousFunction Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

private theorem planar_row_jets {q ρ b : ℝ} {ν : Fin 2}
    {f : Ici (K : ℝ) →ᵇ ℝ} {u : Ici (K : ℝ) → ℝ} (hq : 0 < q) (hρ : 0 < ρ)
    (ht : ∀ y : Ici (K : ℝ), row (kernel none q ν y) (force K (q + ρ) f) y
      (u y - b * Real.exp (-q * (y : ℝ)))) :
    Tendsto (fun t : ℝ => Real.exp (q * t) * u (projIci (K : ℝ) t)) atTop (𝓝 b) ∧
    ∃ U V : ℝ → ℝ, (∀ y : Ici (K : ℝ), u y = U y) ∧
      (∀ y ∈ Ici (K : ℝ), HasDerivWithinAt U (V y) (Ici (K : ℝ)) y) ∧
      (∀ y ∈ Ici (K : ℝ), HasDerivWithinAt V
        (q ^ 2 * U y + force K (q + ρ) f y) (Ici (K : ℝ)) y) :=
  let F := force K (q + ρ) f
  let R := fun y => ∫ t in Ici y, Real.sinh (q * (t - y)) / q * F t
  let D := fun y => ∫ t in Ici y, -Real.cosh (q * (t - y)) * F t
  let U := fun y => b * Real.exp (-q * y) + R y
  let V := fun y => -q * b * Real.exp (-q * y) + D y
  have hF := force_bound (q + ρ) f
  have hgap := lt_add_of_pos_right q hρ
  have hb := RightGreenResponse.right_response_bounds hq hgap (norm_nonneg f) hF.1 hF.2
  have hd := ForwardTailGreen.planar_response_jets hq hρ (norm_nonneg f) hF.1 hF.2
  have he (y : ℝ) := ((hasDerivAt_id' y).const_mul (-q)).exp
  have hr (y : Ici (K : ℝ)) : u y - b * Real.exp (-q * (y : ℝ)) = R y := (ht y).2
  ⟨InterfaceJostGlobalModeFacts.normalized_limit_of_bound (fun t => u (projIci (K : ℝ) t))
      b q (q + ρ) (‖f‖ / ((q + ρ) ^ 2 - q ^ 2)) K hgap (fun y hy => by
        rw [projIci_of_mem hy, div_mul_eq_mul_div]
        exact (congrArg abs (hr ⟨y, hy⟩)).trans_le (hb y hy).2.2.1),
    U, V, fun y => sub_eq_iff_eq_add'.mp (hr y),
    fun y hy => (((he y).const_mul b).hasDerivWithinAt.add (hd y hy).2.2.1).congr_deriv
      (show _ = -q * b * Real.exp (-q * y) + D y by ring),
    fun y hy => (((he y).const_mul (-q * b)).hasDerivWithinAt.add (hd y hy).2.2.2).congr_deriv
      (show _ = q ^ 2 * (b * Real.exp (-q * y) + R y) + F y by ring)⟩

/-- Each planar first variation has the prescribed two terminal coefficients
and solves the forced second-order equations up to and including the cutoff. -/
theorem linearTail_jets {w : ExteriorC2Space β K} {a : ℝ × ℝ} {ρ : ℝ} {f : Forcing K}
    (hρ : 0 < ρ) (ht : linearTail w a ρ f) :
    channels w a ∧ ∀ y : Ici (K : ℝ),
      fieldG w 2 y = 2 * fieldG w 0 y + force K (Real.sqrt 2 + ρ) f.1 y ∧
      fieldH w 2 y = 2 * (β : ℝ) * fieldH w 0 y +
        force K (Real.sqrt (2 * (β : ℝ)) + ρ) f.2 y :=
  have hβ : 0 < 2 * (β : ℝ) := mul_pos zero_lt_two β.property.1
  let ⟨hlG, G, G₁, hG, hdG, hdG₁⟩ :=
    planar_row_jets (u := fieldG w 0) (Real.sqrt_pos.mpr zero_lt_two) hρ (fun y => (ht y).1)
  let ⟨hlH, H, H₁, hH, hdH, hdH₁⟩ :=
    planar_row_jets (u := fieldH w 0) (Real.sqrt_pos.mpr hβ) hρ (fun y => (ht y).2)
  have hG₁ := fieldG_succ_eq_of_hasDerivWithinAt w 0 hG hdG
  have hH₁ := fieldH_succ_eq_of_hasDerivWithinAt w 0 hH hdH
  have hG₂ := fieldG_succ_eq_of_hasDerivWithinAt w 1 hG₁ hdG₁
  have hH₂ := fieldH_succ_eq_of_hasDerivWithinAt w 1 hH₁ hdH₁
  ⟨⟨hlG, hlH⟩, fun y =>
    ⟨(hG₂ y).trans (by rw [hG y, Real.sq_sqrt zero_lt_two.le]),
      (hH₂ y).trans (by rw [hH y, Real.sq_sqrt hβ.le])⟩⟩

end GiantVortex.RightTail
end
