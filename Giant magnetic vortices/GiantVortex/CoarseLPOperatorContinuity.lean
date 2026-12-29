module

public import GiantVortex.CoarseLPStableOperatorContinuity
public import GiantVortex.CoarseLPUnstableOperatorContinuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Genuine norm continuity of the existing complete coarse LP and changing
homogeneous maps on one fixed four-state BCF space. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoarseLPOperatorContinuity

local notation "E" => (Fin 4 → ℝ)
local notation "S" => (Fin 2 → ℝ)

/-- Actual full coarse LP operator-norm continuity. The final context contains
only common positive rate/coefficient margins and the actual input data's
mass/coefficient continuity. Neither output nor kernel convergence is assumed. -/
theorem continuous_linearPart {A : Type*} [MetricSpace A] {Y mStar μ γ C : ℝ}
    (d : A → CoarseLP.Data Y) (hμ : 0 ≤ μ) (hμm : μ < mStar)
    (hγ : 0 < γ) (hC : 0 ≤ C)
    (hμd : ∀ a : A, (d a).μ = μ) (hγd : ∀ a : A, (d a).γ = γ)
    (hCd : ∀ a : A, (d a).C = C)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i))
    (hR : Continuous (fun z : A × Ici Y => (d z.1).R (z.2 : ℝ))) :
    Continuous (fun a : A => CoarseLP.linearPart (d a)) := by
  have hδ : 0 < mStar - μ := sub_pos.mpr hμm
  have hη : 0 < mStar + μ := by linarith
  have hs (i : Fin 2) : Continuous (fun a : A =>
      CoarseLP.stableOperator (d a) ((d a).m i - (d a).μ)
        (CoarseLP.stable_rate_pos (d a) i) (⟨i.val, lt_trans i.isLt (by norm_num)⟩ : Fin 4)) := by
    apply CoarseLPStableOperatorContinuity.continuous_stableOperator
      (δ := mStar - μ) (γ := γ) (C := C) d _ hδ hγ hC
      (fun a => by rw [hμd a]; exact sub_le_sub_right (hmLower a i) μ)
      hγd hCd
    · have hmi := hm i
      have hc : Continuous (fun a : A => (d a).m i - μ) := by fun_prop
      simpa only [hμd] using hc
    · exact hR
  have hu (i : Fin 2) : Continuous (fun a : A =>
      CoarseLP.unstableOperator (d a) ((d a).m i + (d a).μ)
        (CoarseLP.unstable_rate_pos (d a) i) (⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩ : Fin 4)) := by
    apply CoarseLPUnstableOperatorContinuity.continuous_unstableOperator
      (η := mStar + μ) (γ := γ) (C := C) d _ hη hγ hC
      (fun a => by rw [hμd a]; linarith only [hmLower a i])
      hγd hCd
    · have hmi := hm i
      have hc : Continuous (fun a : A => (d a).m i + μ) := by fun_prop
      simpa only [hμd] using hc
    · exact hR
  have hRows (i : Fin 4) : Continuous (fun a : A => CoarseLP.rows (d a) i) := by
    fin_cases i
    · simpa [CoarseLP.rows] using hs 0
    · simpa [CoarseLP.rows] using hs 1
    · simpa [CoarseLP.rows] using hu 0
    · simpa [CoarseLP.rows] using hu 1
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (Metric.tendsto_nhds
    (u := fun a : A => CoarseLP.linearPart (d a)) (a := CoarseLP.linearPart (d b))).mpr
  intro ε hε
  have hev (i : Fin 4) : ∀ᶠ a in 𝓝 b,
      ‖CoarseLP.rows (d a) i - CoarseLP.rows (d b) i‖ < ε / 2 := by
    have h := (Metric.tendsto_nhds
      (u := fun a : A => CoarseLP.rows (d a) i) (a := CoarseLP.rows (d b) i)).mp
      (hRows i).continuousAt (ε / 2) (by positivity)
    filter_upwards [h] with a ha
    rwa [dist_eq_norm (CoarseLP.rows (d a) i) (CoarseLP.rows (d b) i)] at ha
  filter_upwards [Filter.eventually_all.mpr hev] with a ha
  have hOp : ‖CoarseLP.linearPart (d a) - CoarseLP.linearPart (d b)‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε / 2 * ‖w‖)).mpr
    intro y
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2 * ‖w‖)).mpr
    intro i
    change ‖(CoarseLP.rows (d a) i w) y - (CoarseLP.rows (d b) i w) y‖ ≤ _
    have hv := ((CoarseLP.rows (d a) i - CoarseLP.rows (d b) i) w).norm_coe_le_norm y
    exact hv.trans (((CoarseLP.rows (d a) i - CoarseLP.rows (d b) i).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (ha i).le (norm_nonneg w)))
  rw [dist_eq_norm (CoarseLP.linearPart (d a)) (CoarseLP.linearPart (d b))]
  exact hOp.trans_lt (by linarith)

private theorem homogeneous_coefficient_neighborhood {A : Type*} [MetricSpace A]
    {Y L : ℝ} (r : A → Fin 2 → ℝ)
    (hr : ∀ i : Fin 2, Continuous (fun a => r a i)) (b : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 b, ∀ i : Fin 2, ∀ y ∈ Icc Y L,
      |Real.exp (-r a i * (y - Y)) - Real.exp (-r b i * (y - Y))| < ε := by
  apply Filter.eventually_all.mpr
  intro i
  let K : A → ℝ → ℝ := fun a y => Real.exp (-r a i * (y - Y))
  have hK : Continuous K.uncurry := by dsimp only [K, Function.uncurry]; fun_prop
  obtain ⟨v, hv, hsmall⟩ := isCompact_Icc.mem_uniformity_of_prod
    (s := (univ : Set A)) (f := K) hK.continuousOn (mem_univ b)
    (Metric.dist_mem_uniformity hε)
  have hv' : v ∈ 𝓝 b := by simpa only [nhdsWithin_univ] using hv
  filter_upwards [hv'] with a ha y hy
  have h := hsmall a ha y hy
  change dist (K a y) (K b y) < ε at h
  simpa only [Real.dist_eq, K] using h

/-- Norm continuity of the ACTUAL changing homogeneous map, on ALL stable
initial data. Its spatial tail precedes the parameter neighborhood; no bound
on those data, constant homogeneous term, or parameter-space compactness is used. -/
theorem continuous_homogeneous {A : Type*} [MetricSpace A] {Y mStar μ : ℝ}
    (d : A → CoarseLP.Data Y) (hμm : μ < mStar)
    (hμd : ∀ a : A, (d a).μ = μ)
    (hmLower : ∀ (a : A) (i : Fin 2), mStar ≤ (d a).m i)
    (hm : ∀ i : Fin 2, Continuous (fun a => (d a).m i)) :
    Continuous (fun a : A => CoarseLP.homogeneous (d a)) := by
  let r : A → Fin 2 → ℝ := fun a i => (d a).m i - (d a).μ
  have hδ : 0 < mStar - μ := sub_pos.mpr hμm
  have hδr (a : A) (i : Fin 2) : mStar - μ ≤ r a i := by
    dsimp only [r]; rw [hμd a]; exact sub_le_sub_right (hmLower a i) μ
  have hr (i : Fin 2) : Continuous (fun a => r a i) := by
    have hmi := hm i
    have hc : Continuous (fun a : A => (d a).m i - μ) := by fun_prop
    simpa only [r, hμd] using hc
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (Metric.tendsto_nhds
    (u := fun a : A => CoarseLP.homogeneous (d a)) (a := CoarseLP.homogeneous (d b))).mpr
  intro ε hε
  obtain ⟨L, hYL, hL⟩ := CoarseLPParameterTails.exists_homogeneous_cutoff
    (Y := Y) hδ (by positivity : 0 < ε / 16)
  filter_upwards [homogeneous_coefficient_neighborhood r hr b
    (Y := Y) (L := L) (by positivity : 0 < ε / 8)] with a ha
  have hCoeff (y : Ici Y) (i : Fin 2) :
      |Real.exp (-r a i * ((y : ℝ) - Y)) - Real.exp (-r b i * ((y : ℝ) - Y))| ≤ ε / 4 := by
    by_cases hyL : L ≤ (y : ℝ)
    · have hea := CoarseLPParameterTails.homogeneous_tail_bound hδ (hδr a i) hYL hyL
      have heb := CoarseLPParameterTails.homogeneous_tail_bound hδ (hδr b i) hYL hyL
      have hea' : |Real.exp (-r a i * ((y : ℝ) - Y))| ≤
          Real.exp (-(mStar - μ) * (L - Y)) := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact hea
      have heb' : |Real.exp (-r b i * ((y : ℝ) - Y))| ≤
          Real.exp (-(mStar - μ) * (L - Y)) := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact heb
      have hsum := (abs_sub (Real.exp (-r a i * ((y : ℝ) - Y)))
        (Real.exp (-r b i * ((y : ℝ) - Y)))).trans (add_le_add hea' heb')
      exact hsum.trans (by linarith [hL L le_rfl])
    · exact (ha i (y : ℝ) ⟨y.property, (lt_of_not_ge hyL).le⟩).le.trans (by linarith)
  have hOp : ‖CoarseLP.homogeneous (d a) - CoarseLP.homogeneous (d b)‖ ≤ ε / 4 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε / 4 * ‖u‖)).mpr
    intro y
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 4 * ‖u‖)).mpr
    intro i
    have hBound (j : Fin 2) :
        |Real.exp (-r a j * ((y : ℝ) - Y)) * u j -
          Real.exp (-r b j * ((y : ℝ) - Y)) * u j| ≤ ε / 4 * ‖u‖ := by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hCoeff y j)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u j)
        (abs_nonneg _) (by positivity)
    change ‖CoarseLP.homogeneous (d a) u y i - CoarseLP.homogeneous (d b) u y i‖ ≤ _
    rw [CoarseLP.homogeneous_apply, CoarseLP.homogeneous_apply]
    fin_cases i
    · exact hBound 0
    · exact hBound 1
    · change ‖(0 : ℝ) - 0‖ ≤ ε / 4 * ‖u‖
      rw [sub_self, norm_zero]
      positivity
    · change ‖(0 : ℝ) - 0‖ ≤ ε / 4 * ‖u‖
      rw [sub_self, norm_zero]
      positivity
  rw [dist_eq_norm (CoarseLP.homogeneous (d a)) (CoarseLP.homogeneous (d b))]
  exact hOp.trans_lt (by linarith)

end GiantVortex.CoarseLPOperatorContinuity

end
