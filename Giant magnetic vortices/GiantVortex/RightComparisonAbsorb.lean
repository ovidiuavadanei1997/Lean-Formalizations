module

public import GiantVortex.RightComparisonPolarization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Subtract the fixed-point and variation equations. Absorption gives
the resolvent estimate on each right-hand side, including the mixed variation. -/

noncomputable section
public section
namespace GiantVortex.RightTail

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def operatorBounds (L : (ℝ × ℝ) →L[ℝ] E) (V : F →L[ℝ] E) (c : ℝ) : Prop :=
  (∀ t, ‖L t‖ ≤ c*(|t.1|+|t.2|)) ∧ ∀ f, ‖V f‖ ≤ c*‖f‖

@[expose] def residual (L L' : (ℝ × ℝ) →L[ℝ] E) (V V' : F →L[ℝ] E)
    (W : E → ℝ) (H d : ℝ) : Prop :=
  ∀ t f g, W (L t + V f - (L' t + V' g)) ≤ H * (|t.1|+|t.2|+‖g‖) + d*‖f-g‖

@[expose] def closeJets (W : E → ℝ) (C : ℝ) (U T : ℝ × ℝ → E) : Prop :=
  ∀ z ∈ disk, W (U z - T z) ≤ C ∧
    (∀ x, ‖x‖ ≤ 1 → W (d1 U z x - d1 T z x) ≤ C) ∧
    (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → W (d2 U z x y - d2 T z x y) ≤ C)

variable {S : E → F} {W : E → ℝ} {M b c d H : ℝ}
    {L L' : (ℝ × ℝ) →L[ℝ] E} {V V' : F →L[ℝ] E}
    {U T : ℝ × ℝ → E} {a : ℝ × ℝ}

theorem absorb_comparison (hb : 0 < b) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hH : 0 < H) (ha : |a.1|+|a.2| ≤ M)
    (hw : weightLaw W) (hs : smallSource S b c) (hws : weightedSmall S W b c d)
    (ho : operatorBounds L V c) (ho' : operatorBounds L' V' c)
    (hr : residual L L' V V' W H d)
    (hu : solves S L V a b U) (hv : solves S L' V' a b T) :
    closeJets W (2*(H*(M+2+b+c))) U T := by
  intro z hz
  have hM := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ha
  have hu₀ := (hu.2 z hz).1
  have hv₀ := (hv.2 z hz).1
  have hu' := fun t ht => (hu.2 t ht).2
  have hv' := fun t ht => (hv.2 t ht).2
  let A := H*(M+2+b+c)
  have hA : 0 < A := by unfold A; positivity
  have he (t : ℝ × ℝ) (g : F) (ht : |t.1|+|t.2| ≤ M+2) (hg : ‖g‖ ≤ b+c) :
      H*(|t.1|+|t.2|+‖g‖) ≤ A :=
    mul_le_mul_of_nonneg_left ((add_le_add ht hg).trans_eq (add_assoc _ _ _).symm) hH.le
  have h₀ : W (U z-T z) ≤ 2*A := by
    have h := hr (a+z) (S (U z)) (S (T z))
    rw [← hu' z hz, ← hv' z hz] at h
    have h₁ := he (a+z) (S (T z)) (disk_amplitude_bound ha hz)
      ((source_zero_le hs hc hv₀).trans (by linarith))
    have h₂ := hws.2.2 _ _ (hu₀.trans (by linarith)) (hv₀.trans (by linarith))
    linarith only [h,h₁,h₂,hA]
  have hx := fun {x : ℝ × ℝ} (h : ‖x‖ ≤ 1) => crude_first hs hc ho.1 ho.2 hu hz h
  have hy := fun {x : ℝ × ℝ} (h : ‖x‖ ≤ 1) => crude_first hs hc ho'.1 ho'.2 hv hz h
  have h₁ (x : ℝ × ℝ) (h : ‖x‖ ≤ 1) : W (d1 U z x - d1 T z x) ≤ 2*A := by
    have hi := hr x (d1 S (U z) (d1 U z x)) (d1 S (T z) (d1 T z x))
    rw [← first_variation hs.1 hu.1 hu' hz x, ← first_variation hs.1 hv.1 hv' hz x] at hi
    have hj := he x _ ((unit_pair h).trans (by linarith)) ((hy h).2.trans (by linarith))
    have hk := weighted_first hw hd hws (hu₀.trans (by linarith)) (hv₀.trans (by linarith))
      (hx h).1 (hy h).1
    linarith only [hi,hj,hk,h₀,hA]
  refine ⟨h₀,h₁,?_⟩
  intro x y h k
  have hU := crude_second hs hc ho.1 ho.2 hu hz h k
  have hT := crude_second hs hc ho'.1 ho'.2 hv hz h k
  have hi := hr 0 (forcingSecond S (U z) (d1 U z x) (d1 U z y) (d2 U z x y))
    (forcingSecond S (T z) (d1 T z x) (d1 T z y) (d2 T z x y))
  have hj := he 0 _ (by simp only [Prod.fst_zero,Prod.snd_zero,abs_zero]; linarith)
    (hT.2.trans (by linarith))
  have hk := weighted_forcing hw hd hws hu₀ hv₀ (hx h).1 (hy h).1 (hx k).1 (hy k).1 hU.1 hT.1
  rw [map_zero, map_zero, zero_add, zero_add] at hi
  have eU : d2 U z x y = V (forcingSecond S (U z) (d1 U z x) (d1 U z y) (d2 U z x y)) :=
    second_variation hs.1 hu.1 hu' hz x y
  have eT : d2 T z x y = V' (forcingSecond S (T z) (d1 T z x) (d1 T z y) (d2 T z x y)) :=
    second_variation hs.1 hv.1 hv' hz x y
  rw [← eU, ← eT] at hi
  change _ ≤ 2*A
  linarith only [hi,hj,hk,h₀,h₁ x h,h₁ y k]

end GiantVortex.RightTail
end
