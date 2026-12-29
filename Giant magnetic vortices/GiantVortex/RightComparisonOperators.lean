module

public import GiantVortex.RightComparisonAbsorb
public import GiantVortex.RightComparisonNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common bounds for the homogeneous and forced operators. The residual
splits into two changes of kernel and a change of the source. -/

public section
open Set
namespace GiantVortex.RightTail

theorem comparison_operators (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) (r : Option ℝ),
      1 ≤ (K : ℝ) →
      4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      large r (Real.sqrt 2) → large r (Real.sqrt (2 * (β : ℝ))) →
      ∃ L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K, ∃ V : Forcing K →L[ℝ] ExteriorC2Space β K,
        basis r L ∧ (∀ f, acts r ρ f (V f)) ∧ operatorBounds L V c := by
  obtain ⟨A, _, hl⟩ := exists_modes ρ hρ
  obtain ⟨B, hB, hv⟩ := exists_response ρ hρ
  refine ⟨max 1 (max A B), le_max_left _ _, ?_⟩
  intro β K r hK hg hm hμ
  obtain ⟨L,hL⟩ := hl β K r hK hg hm hμ
  obtain ⟨V,hV⟩ := hv β K r hK hg hm hμ
  have he : Real.exp (-ρ * (K : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) K.property.le)
  have hc := le_max_right (1:ℝ) (max A B)
  refine ⟨L,V,fun z => (hL z).2,fun f => (hV f).1,?_,?_⟩
  · intro t
    exact (hL t).1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) (by positivity))
  · intro f
    exact (hV f).2.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hB.le he).trans ((le_max_right _ _).trans hc)) (norm_nonneg _))

theorem solve_from_volterra {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {ρ b : ℝ}
    {r : Option ℝ} {a : ℝ × ℝ} {S : ExteriorC2Space β K → Forcing K}
    {L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K} {V : Forcing K →L[ℝ] ExteriorC2Space β K}
    {U : ℝ × ℝ → ExteriorC2Space β K}
    (hs : scaled ρ S) (hl : basis r L) (hv : ∀ f, acts r ρ f (V f))
    (hU : ContDiffOn ℝ 2 U disk)
    (hu : ∀ z ∈ disk, ‖U z‖ ≤ b ∧ volterra r (a+z) (U z) (U z)) :
    solves S L V a b U := by
  refine ⟨hU, ?_⟩
  intro z hz
  refine ⟨(hu z hz).1, volterra_unique (hu z hz).2 (volterra_of_rows (hl _) ?_)⟩
  intro x
  refine ⟨row_of_scaled ((hv (S (U z))) x).1 ?_, row_of_scaled ((hv (S (U z))) x).2 ?_⟩
  · intro t
    simpa only [source, HalfLineC1.extend_coe] using (hs (U z) t).1
  · intro t
    simpa only [source, HalfLineC1.extend_coe] using (hs (U z) t).2

theorem residual_of_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L L' : (ℝ × ℝ) →L[ℝ] E} {V V' : F →L[ℝ] E}
    {W : E → ℝ} {c H t : ℝ} (ht : 0 ≤ t) (hw : weightLaw W)
    (hbound : ∀ u, W u ≤ t*‖u‖) (ho : operatorBounds L V c)
    (hl : ∀ z, W (L z - L' z) ≤ H*(|z.1|+|z.2|))
    (hv : ∀ f, W (V f - V' f) ≤ H*‖f‖) :
    residual L L' V V' W H (c*t) := by
  intro z f g
  have he : L z + V f - (L' z + V' g) = (L z-L' z + (V g-V' g)) + V (f-g) := by
    rw [map_sub]
    abel
  rw [he]
  exact (hw.2.1 _ _).trans ((add_le_add
    ((hw.2.1 _ _).trans (add_le_add (hl z) (hv g)))
    ((hbound _).trans (mul_le_mul_of_nonneg_left (ho.2 _) ht))).trans_eq (by ring))

theorem wNorm_law {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {R : ℝ}
    (hK : 1 ≤ (K : ℝ)) (hR : 1 ≤ R) : weightLaw (wNorm (β:=β) (K:=K) R) :=
  ⟨wNorm_nonneg hK hR, wNorm_add hK hR, wNorm_smul hK hR⟩

end GiantVortex.RightTail
end
