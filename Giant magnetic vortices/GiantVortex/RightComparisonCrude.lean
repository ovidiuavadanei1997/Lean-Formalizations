module

public import GiantVortex.RightComparisonVariations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform unweighted bounds for the differentiated equations.
A larger cutoff allows the bounded displacements in the cubic identities. -/

noncomputable section
public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def solves (S : E → F) (L : (ℝ × ℝ) →L[ℝ] E) (V : F →L[ℝ] E)
    (a : ℝ × ℝ) (b : ℝ) (U : ℝ × ℝ → E) : Prop :=
  ContDiffOn ℝ 2 U disk ∧ ∀ z ∈ disk, ‖U z‖ ≤ b ∧ U z = L (a+z) + V (S (U z))

@[expose] def cubicSecond (S : E → F) : Prop :=
  ∀ u x y, d2 S u x y = (1/2:ℝ) • (d1 S (u+y) x - d1 S (u-y) x)

@[expose] def smallSource (S : E → F) (b c : ℝ) : Prop :=
  ContDiff ℝ 2 S ∧ S 0 = 0 ∧ cubicSecond S ∧
  ∀ u v, ‖u‖ ≤ b+20*c → ‖v‖ ≤ b+20*c → c * ‖S u-S v‖ ≤ ‖u-v‖ / 32

@[expose] def forcingSecond (S : E → F) (u x y w : E) :=
  d1 S u w + d2 S u x y

variable {S : E → F} {b c : ℝ}

theorem source_d1_le (h : smallSource S b c) (hc : 1 ≤ c)
    {u : E} (hu : ‖u‖ < b+20*c) (x : E) : c * ‖d1 S u x‖ ≤ ‖x‖/32 := by
  have hp := zero_lt_one.trans_le hc
  have hd := ((h.1.differentiable (by norm_num)) u).hasFDerivAt
  have hn : ‖fderiv ℝ S u‖ ≤ 1 / (32*c) := by
    apply hd.le_of_lip' (by positivity)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith only [h.2.2.2 v u (le_of_lt hv) hu.le]
  have hx := (fderiv ℝ S u).le_of_opNorm_le hn x
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  unfold d1
  linarith only [hx]

theorem source_d2_le (h : smallSource S b c) (hc : 1 ≤ c)
    {u : E} (hu : ‖u‖ ≤ b) (x : E) {y : E} (hy : ‖y‖ ≤ 4*c) :
    c * ‖d2 S u x y‖ ≤ ‖x‖/32 := by
  have ha := source_d1_le h hc ((norm_add_le u y).trans_lt (by linarith)) x
  have hd := source_d1_le h hc ((norm_sub_le u y).trans_lt (by linarith)) x
  rw [h.2.2.1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have he := mul_le_mul_of_nonneg_left (norm_sub_le (d1 S (u+y) x) (d1 S (u-y) x))
    (zero_le_one.trans hc)
  linarith only [ha,hd,he]

theorem source_zero_le (h : smallSource S b c) (hc : 1 ≤ c) {u : E}
    (hu : ‖u‖ ≤ b) : ‖S u‖ ≤ b := by
  have hn := norm_nonneg u
  have hs := h.2.2.2 u 0 (by linarith) (by rw [norm_zero]; linarith)
  rw [h.2.1, sub_zero, sub_zero] at hs
  linarith only [hs, hu, hn, le_mul_of_one_le_left (norm_nonneg (S u)) hc]

variable {L : (ℝ × ℝ) →L[ℝ] E} {V : F →L[ℝ] E} {U : ℝ × ℝ → E}
    {a z : ℝ × ℝ}

theorem unit_pair {h : ℝ × ℝ} (hh : ‖h‖ ≤ 1) : |h.1| + |h.2| ≤ 2 := by
  have hx : |h.1| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans ((norm_fst_le h).trans hh)
  have hy : |h.2| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans ((norm_snd_le h).trans hh)
  linarith only [hx,hy]

theorem crude_first (h : smallSource S b c) (hc : 1 ≤ c)
    (hl : ∀ t, ‖L t‖ ≤ c*(|t.1|+|t.2|)) (hv : ∀ f, ‖V f‖ ≤ c*‖f‖)
    (hu : solves S L V a b U) (hz : z ∈ disk) {x : ℝ × ℝ} (hx : ‖x‖ ≤ 1) :
    ‖d1 U z x‖ ≤ 4*c ∧ ‖d1 S (U z) (d1 U z x)‖ ≤ c := by
  have he := first_variation h.1 hu.1 (fun t ht => (hu.2 t ht).2) hz x
  let f := d1 S (U z) (d1 U z x)
  have hf : c * ‖f‖ ≤ ‖d1 U z x‖ / 32 :=
    source_d1_le h hc ((hu.2 z hz).1.trans_lt (by linarith)) _
  have hn : ‖d1 U z x‖ ≤ c*2 + c*‖f‖ :=
    (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add
      ((hl x).trans (mul_le_mul_of_nonneg_left (unit_pair hx) (zero_le_one.trans hc))) (hv f)))
  change _ ∧ ‖f‖ ≤ c
  constructor <;> linarith only [hf,hn,hc,le_mul_of_one_le_left (norm_nonneg f) hc]

theorem crude_second (h : smallSource S b c) (hc : 1 ≤ c)
    (hl : ∀ t, ‖L t‖ ≤ c*(|t.1|+|t.2|)) (hv : ∀ f, ‖V f‖ ≤ c*‖f‖)
    (hu : solves S L V a b U) (hz : z ∈ disk) {x y : ℝ × ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖d2 U z x y‖ ≤ 4*c ∧
    ‖forcingSecond S (U z) (d1 U z x) (d1 U z y) (d2 U z x y)‖ ≤ c := by
  have he := second_variation h.1 hu.1 (fun t ht => (hu.2 t ht).2) hz x y
  let f := forcingSecond S (U z) (d1 U z x) (d1 U z y) (d2 U z x y)
  have hx' := (crude_first h hc hl hv hu hz hx).1
  have hy' := (crude_first h hc hl hv hu hz hy).1
  have hf : c * ‖f‖ ≤ ‖d2 U z x y‖ / 32 + ‖d1 U z x‖ / 32 := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (zero_le_one.trans hc)).trans ?_
    rw [mul_add]
    exact add_le_add (source_d1_le h hc ((hu.2 z hz).1.trans_lt (by linarith)) _)
      (source_d2_le h hc (hu.2 z hz).1 _ hy')
  have hn : ‖d2 U z x y‖ ≤ c*‖f‖ := (congrArg norm he).le.trans (hv f)
  change _ ∧ ‖f‖ ≤ c
  constructor <;> linarith only [hf,hn,hc,hx',le_mul_of_one_le_left (norm_nonneg f) hc]

end GiantVortex.RightTail
end
