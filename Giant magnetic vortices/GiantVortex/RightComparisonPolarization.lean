module

public import GiantVortex.RightComparisonCrude
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact polarization of a cubic turns the source comparison into
comparisons for its two derivatives, with bounded shifts of the inputs. -/

noncomputable section
public section
namespace GiantVortex.RightTail

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def cubicFirst (S : E → F) : Prop :=
  ∀ u x, d1 S u x = (2/3:ℝ) • (S (u+x) - S (u-x)) -
    (1/12:ℝ) • (S (u+(2:ℝ) • x) - S (u-(2:ℝ) • x))

@[expose] def weightLaw (W : E → ℝ) : Prop :=
  (∀ u, 0 ≤ W u) ∧ (∀ u v, W (u+v) ≤ W u + W v) ∧
  (∀ (a : ℝ) u, W (a • u) ≤ |a| * W u)

@[expose] def weightedSmall (S : E → F) (W : E → ℝ) (b c d : ℝ) : Prop :=
  cubicFirst S ∧ cubicSecond S ∧
  ∀ u v, ‖u‖ ≤ b+20*c → ‖v‖ ≤ b+20*c → d * ‖S u-S v‖ ≤ W (u-v) / 32

variable {S : E → F} {W : E → ℝ} {b c d : ℝ}

private theorem shift_weight (hw : weightLaw W) (u v x y : E) (t : ℝ) (ht : |t| ≤ 2) :
    W ((u+t • x)-(v+t • y)) ≤ W (u-v) + 2 * W (x-y) := by
  rw [add_sub_add_comm, ← smul_sub]
  exact (hw.2.1 _ _).trans (add_le_add le_rfl ((hw.2.2 _ _).trans
    (mul_le_mul_of_nonneg_right ht (hw.1 _))))

private theorem shift_norm {u x : E} (hu : ‖u‖ ≤ b+4*c) (hx : ‖x‖ ≤ 4*c)
    (t : ℝ) (ht : |t| ≤ 2) : ‖u+t • x‖ ≤ b+20*c := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  linarith only [hu,hx,norm_nonneg x,mul_le_mul_of_nonneg_right ht (norm_nonneg x)]

omit [NormedSpace ℝ F] in
private theorem paired_sub {x y u v : F} {A : ℝ} (hd : 0 ≤ d)
    (ha : d * ‖x-u‖ ≤ A) (hb : d * ‖y-v‖ ≤ A) :
    d * ‖(x-y)-(u-v)‖ ≤ 2*A := by
  rw [show x-y-(u-v) = x-u-(y-v) by abel]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd).trans
    (by rw [mul_add,two_mul]; exact add_le_add ha hb)

theorem weighted_first (hw : weightLaw W) (hd : 0 ≤ d) (hs : weightedSmall S W b c d)
    {u v x y : E} (hu : ‖u‖ ≤ b+4*c) (hv : ‖v‖ ≤ b+4*c)
    (hx : ‖x‖ ≤ 4*c) (hy : ‖y‖ ≤ 4*c) :
    d * ‖d1 S u x - d1 S v y‖ ≤ (W (u-v) + 2*W (x-y))/16 := by
  let A := (W (u-v) + 2*W (x-y))/32
  have ha (t : ℝ) (ht : |t| ≤ 2) :
      d * ‖S (u+t • x) - S (v+t • y)‖ ≤ A :=
    (hs.2.2 _ _ (shift_norm hu hx t ht) (shift_norm hv hy t ht)).trans
      (div_le_div_of_nonneg_right (shift_weight hw u v x y t ht) (by norm_num))
  have hp := paired_sub hd (ha 1 (by norm_num)) (ha (-1) (by norm_num))
  have hq := paired_sub hd (ha 2 (by norm_num)) (ha (-2) (by norm_num))
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at hp hq
  rw [hs.1, hs.1, sub_sub_sub_comm, ← smul_sub, ← smul_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2/3), abs_of_pos (by norm_num : (0:ℝ) < 1/12)]
  unfold A at hp hq
  linarith only [hp,hq,hw.1 (u-v),hw.1 (x-y)]

theorem weighted_second (hw : weightLaw W) (hd : 0 ≤ d) (hs : weightedSmall S W b c d)
    {u v x y p q : E} (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b)
    (hx : ‖x‖ ≤ 4*c) (hy : ‖y‖ ≤ 4*c) (hp : ‖p‖ ≤ 4*c) (hq : ‖q‖ ≤ 4*c) :
    d * ‖d2 S u x p - d2 S v y q‖ ≤ (W (u-v) + 2*W (p-q) + 2*W (x-y))/16 := by
  let A := (W (u-v) + 2*W (p-q) + 2*W (x-y))/16
  have ha (t : ℝ) (ht : |t| = 1) :
      d * ‖d1 S (u+t • p) x - d1 S (v+t • q) y‖ ≤ A := by
    have h₁ : ‖u + t • p‖ ≤ b+4*c := (norm_add_le _ _).trans
      (by rw [norm_smul,Real.norm_eq_abs,ht,one_mul]; exact add_le_add hu hp)
    have h₂ : ‖v + t • q‖ ≤ b+4*c := (norm_add_le _ _).trans
      (by rw [norm_smul,Real.norm_eq_abs,ht,one_mul]; exact add_le_add hv hq)
    exact (weighted_first hw hd hs h₁ h₂ hx hy).trans (div_le_div_of_nonneg_right
      (add_le_add (shift_weight hw u v p q t (ht.le.trans (by norm_num))) le_rfl) (by norm_num))
  have h := paired_sub hd (ha 1 (by norm_num)) (ha (-1) (by norm_num))
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h
  rw [hs.2.1, hs.2.1, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  unfold A at h
  linarith only [h]

theorem weighted_forcing (hw : weightLaw W) (hd : 0 ≤ d) (hs : weightedSmall S W b c d)
    {u v x y p q m n : E} (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b)
    (hx : ‖x‖ ≤ 4*c) (hy : ‖y‖ ≤ 4*c) (hp : ‖p‖ ≤ 4*c) (hq : ‖q‖ ≤ 4*c)
    (hm : ‖m‖ ≤ 4*c) (hn : ‖n‖ ≤ 4*c) :
    d * ‖forcingSecond S u x p m - forcingSecond S v y q n‖ ≤
      (W (u-v) + W (p-q) + W (x-y) + W (m-n))/8 := by
  have hc := (norm_nonneg x).trans hx
  have h₁ := weighted_first hw hd hs (hu.trans (le_add_of_nonneg_right hc))
    (hv.trans (le_add_of_nonneg_right hc)) hm hn
  have h₂ := weighted_second hw hd hs hu hv hx hy hp hq
  rw [forcingSecond, forcingSecond, add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd).trans (by linarith only [h₁,h₂])

end GiantVortex.RightTail
end
