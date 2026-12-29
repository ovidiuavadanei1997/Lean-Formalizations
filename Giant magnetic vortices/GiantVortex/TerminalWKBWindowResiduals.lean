module

public import GiantVortex.FiniteWeberOperatorRestriction
public import GiantVortex.FiniteWeberVolterraTruncation
public import GiantVortex.TerminalWKBRayTruncation
import Mathlib.Tactic.Ring

/-! The finite and limiting Volterra equations restricted to one common
window. Their residuals are bounded by their genuine remote defect masses. -/

public section
open Set MeasureTheory
open GiantVortex.FiniteWeberVolterra
namespace GiantVortex.TerminalWKB

theorem norm_finite_window_residual_le {p E f : ℝ → ℝ} {L M T F : ℝ}
    (hLM : L ≤ M) (hMT : M ≤ T)
    (hp : ContinuousOn p (Icc L T)) (hE : ContinuousOn E (Icc L T))
    (hf : ContinuousOn f (Icc L T)) (hp0 : ∀ s ∈ Icc L T, 0 < p s)
    (hF : 0 ≤ F) (hbound : ∀ s ∈ Icc M T, |f s| ≤ F)
    (hfix : ∀ x ∈ Icc L M, f x = 1 + terminalValue p E f L T x) :
    let sub : Icc L M ⊆ Icc L T := Icc_subset_Icc le_rfl hMT
    let v : C(Icc L M, ℝ) := ⟨fun x => f x, (hf.mono sub).domRestrict⟩
    ‖v - 1 - terminalOperator hLM (hp.mono sub) (hE.mono sub)
      (fun s hs => hp0 s (sub hs)) v‖ ≤
      (∫ s in M..T, |E s| / p s) * (F / 2) := by
  dsimp only
  apply (ContinuousMap.norm_le _ (mul_nonneg
    (weighted_mass_nonneg hMT (fun s hs => hp0 s ⟨hLM.trans hs.1, hs.2⟩))
    (div_nonneg hF zero_le_two))).2
  intro x
  change |f x - 1 - terminalOperator hLM _ _ _ _ x| ≤ _
  rw [terminalOperator_restrict_apply (hf := hf.mono (Icc_subset_Icc le_rfl hMT))]
  calc
    _ = |terminalValue p E f L T x - terminalValue p E f L M x| := by
      rw [hfix x x.property]
      ring_nf
    _ ≤ _ := abs_terminalValue_sub_truncation_le hp hE hf hp0 x.property hMT hbound

theorem norm_ray_window_residual_le {p E f : ℝ → ℝ} {L M F : ℝ}
    (hLM : L ≤ M) (hp : Continuous p) (hp0 : ∀ s, 0 < p s)
    (hE : Continuous E) (hf : Continuous f)
    (hi : IntegrableOn (fun s => |E s| / p s) (Ici L))
    (hF : 0 ≤ F) (hbound : ∀ s ∈ Ici L, |f s| ≤ F)
    (hfix : ∀ x ∈ Icc L M, f x = 1 + rayValue p E f L x) :
    let v : C(Icc L M, ℝ) := ⟨fun x => f x, hf.comp continuous_subtype_val⟩
    ‖v - 1 - terminalOperator hLM hp.continuousOn hE.continuousOn
      (fun s _ => hp0 s) v‖ ≤ (∫ s in Ici M, |E s| / p s) * (F / 2) := by
  dsimp only
  apply (ContinuousMap.norm_le _ (mul_nonneg
    (integral_nonneg (fun s => div_nonneg (abs_nonneg _) (hp0 s).le))
    (div_nonneg hF zero_le_two))).2
  intro x
  change |f x - 1 - terminalOperator hLM _ _ _ _ x| ≤ _
  rw [terminalOperator_restrict_apply (hf := hf.continuousOn)]
  calc
    _ = |rayValue p E f L x - terminalValue p E f L M x| := by
      rw [hfix x x.property]
      ring_nf
    _ ≤ _ := abs_rayValue_sub_truncation_le hp hp0 hE hf hi hbound x.property

end GiantVortex.TerminalWKB
end
