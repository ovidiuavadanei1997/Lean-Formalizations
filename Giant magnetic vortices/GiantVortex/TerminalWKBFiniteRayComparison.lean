module

public import GiantVortex.TerminalWKBWindowResiduals
public import GiantVortex.LinearAffineResidualComparison

/-! Comparing the actual finite and infinite Volterra equations on a common
window, retaining both remote tails and the coefficient-operator difference. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

theorem abs_finite_sub_ray_le {p E f q H v : ℝ → ℝ} {L M T F F₀ : ℝ}
    (hLM : L ≤ M) (hMT : M ≤ T)
    (hp : ContinuousOn p (Icc L T)) (hE : ContinuousOn E (Icc L T))
    (hf : ContinuousOn f (Icc L T)) (hp0 : ∀ s ∈ Icc L T, 0 < p s)
    (hq : Continuous q) (hq0 : ∀ s, 0 < q s) (hH : Continuous H) (hv : Continuous v)
    (hi : IntegrableOn (fun s => |H s| / q s) (Ici L))
    (hF : 0 ≤ F) (hF₀ : 0 ≤ F₀)
    (hbound : ∀ s ∈ Icc M T, |f s| ≤ F) (hbound₀ : ∀ s ∈ Ici L, |v s| ≤ F₀)
    (hfix : ∀ x ∈ Icc L M, f x = 1 + terminalValue p E f L T x)
    (hfix₀ : ∀ x ∈ Icc L M, v x = 1 + rayValue q H v L x)
    (hmass : (∫ s in L..M, |E s| / p s) ≤ 1) :
    let sub : Icc L M ⊆ Icc L T := Icc_subset_Icc le_rfl hMT
    ∀ x ∈ Icc L M, |f x - v x| ≤
      2 * ((∫ s in M..T, |E s| / p s) * (F / 2) +
        (∫ s in Ici M, |H s| / q s) * (F₀ / 2) +
        ‖terminalOperator hLM (hp.mono sub) (hE.mono sub) (fun s hs => hp0 s (sub hs)) -
          terminalOperator hLM hq.continuousOn hH.continuousOn (fun s _ => hq0 s)‖ * F₀) := by
  dsimp only
  let sub : Icc L M ⊆ Icc L T := Icc_subset_Icc le_rfl hMT
  let fc : C(Icc L M, ℝ) := ⟨fun x => f x, (hf.mono sub).domRestrict⟩
  let vc : C(Icc L M, ℝ) := ⟨fun x => v x, hv.comp continuous_subtype_val⟩
  let A := terminalOperator hLM (hp.mono sub) (hE.mono sub) (fun s hs => hp0 s (sub hs))
  let A₀ := terminalOperator hLM hq.continuousOn hH.continuousOn (fun s _ => hq0 s)
  have hA : ‖A‖ ≤ (1 / 2 : ℝ) :=
    (norm_terminalOperator_le hLM (hp.mono sub) (hE.mono sub)
      (fun s hs => hp0 s (sub hs))).trans (div_le_div_of_nonneg_right hmass zero_le_two)
  have hr : ‖fc - vc‖ ≤ 2 * ((∫ s in M..T, |E s| / p s) * (F / 2) +
      (∫ s in Ici M, |H s| / q s) * (F₀ / 2) + ‖A - A₀‖ * ‖vc‖) :=
    LinearAffineFixedPoint.norm_sub_le_of_residual_bounds A A₀ 1 fc vc hA
      (norm_finite_window_residual_le hLM hMT hp hE hf hp0 hF hbound hfix)
      (norm_ray_window_residual_le hLM hq hq0 hH hv hi hF₀ hbound₀ hfix₀)
  have hvc : ‖vc‖ ≤ F₀ := (ContinuousMap.norm_le vc hF₀).2
    (fun x => by change |v x| ≤ F₀; exact hbound₀ x x.property.1)
  intro x hx
  exact (show |f x - v x| ≤ ‖fc - vc‖ from ContinuousMap.norm_coe_le_norm (fc - vc) ⟨x, hx⟩).trans
    (hr.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvc (norm_nonneg (A - A₀)))) zero_le_two))

end GiantVortex.TerminalWKB
end
