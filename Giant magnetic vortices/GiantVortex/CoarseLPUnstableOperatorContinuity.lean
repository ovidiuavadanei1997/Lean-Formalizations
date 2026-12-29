module

public import GiantVortex.CoarseLPParameterKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual unstable coarse LP operator-norm continuity. The output cutoff and
the independent integration cutoff precede every parameter neighborhood. -/

public section

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.CoarseLPUnstableOperatorContinuity

local notation "E" => (Fin 4 → ℝ)

private theorem decay_cutoff {σ D lower ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N : ℝ, lower ≤ N ∧ D * Real.exp (-σ * N) < ε := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hσ))
  have hlim : Tendsto (fun N : ℝ => D * Real.exp (-σ * N)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using he.const_mul D
  obtain ⟨N, hsmall, hN⟩ :=
    ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop lower)).exists
  exact ⟨N, hN, hsmall⟩

/-- Genuine norm continuity of each existing unstable integral operator.
Finite and infinite integrability, spatial tails and integration tails are
all produced from the actual coefficient data. -/
theorem continuous_unstableOperator {A : Type*} [MetricSpace A] {Y η γ C : ℝ}
    (d : A → CoarseLP.Data Y) (r : A → ℝ)
    (hη : 0 < η) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hηr : ∀ a : A, η ≤ r a)
    (hγd : ∀ a : A, (d a).γ = γ) (hCd : ∀ a : A, (d a).C = C)
    (hr : Continuous r)
    (hR : Continuous (fun z : A × Ici Y => (d z.1).R (z.2 : ℝ))) (i : Fin 4) :
    Continuous (fun a : A =>
      CoarseLP.unstableOperator (d a) (r a) (lt_of_lt_of_le hη (hηr a)) i) := by
  let Lp := fun a : A => CoarseLP.unstableOperator (d a) (r a)
    (lt_of_lt_of_le hη (hηr a)) i
  let U : ℝ → ℝ := fun y => C * Real.exp (-γ * y) / (η + γ)
  have hU (y : ℝ) : 0 ≤ U y := by dsimp only [U]; positivity
  have hValue (a : A) (w : Ici Y →ᵇ E) (y : Ici Y) :
      ‖Lp a w y‖ ≤ U (y : ℝ) * ‖w‖ := by
    change ‖-(∫ s : ℝ in Ici (y : ℝ),
      Real.exp (-r a * (s - (y : ℝ))) * CoarseLP.forcing (d a) w s i)‖ ≤ _
    exact (CoarseLPParameterKernel.unstable_value_le (d a) (r a) hη (hηr a)
      (hγd a) (hCd a) w i y).2
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (Metric.tendsto_nhds (u := Lp) (a := Lp b)).mpr
  intro ε hε
  obtain ⟨L, hYL, hL⟩ := CoarseLPParameterTails.exists_output_cutoff
    (δ := 1) (η := η) (γ := γ) (C := C) (Y := Y)
    zero_lt_one hη hγ hC (by positivity : 0 < ε / 32)
  have hUcut (y : ℝ) (hy : L ≤ y) : U y ≤ ε / 32 := by
    have hS : 0 ≤ (C / γ) * Real.exp (-γ * Y) * Real.exp (-(1 : ℝ) * (y - Y) / 2) +
        (C / 1) * Real.exp (-γ * (y + Y) / 2) := by positivity
    exact (le_add_of_nonneg_left hS).trans (hL y hy).le
  obtain ⟨N, hLN, hN⟩ := decay_cutoff
    (σ := η + γ) (D := C * Real.exp (η * L) / (η + γ)) (lower := L)
    (add_pos hη hγ) (by positivity : 0 < ε / 32)
  let T : ℝ := C * Real.exp (η * L) * Real.exp (-(η + γ) * N) / (η + γ)
  have hT : T < ε / 32 := by simpa only [T, div_mul_eq_mul_div] using hN
  have hYN : Y ≤ N := hYL.trans hLN
  let ρ : ℝ := ε / (8 * (N - Y + 1))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hFinite : ρ * (N - Y) ≤ ε / 8 := by
    have hden : 0 < N - Y + 1 := by linarith
    have hFrac : (N - Y) / (N - Y + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
    calc
      ρ * (N - Y) = (ε / 8) * ((N - Y) / (N - Y + 1)) := by
        dsimp only [ρ]
        field_simp [ne_of_gt hden]
      _ ≤ (ε / 8) * 1 := mul_le_mul_of_nonneg_left hFrac (by positivity)
      _ = _ := mul_one _
  filter_upwards [CoarseLPParameterKernel.eventually_kernel_on_rectangle d r hr hR b L N ρ hρ]
    with a ha
  have hOp : ‖Lp a - Lp b‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε / 2 * ‖w‖)).mpr
    intro y
    change ‖Lp a w y - Lp b w y‖ ≤ ε / 2 * ‖w‖
    by_cases hyL : L ≤ (y : ℝ)
    · calc
        _ ≤ ‖Lp a w y‖ + ‖Lp b w y‖ := norm_sub_le _ _
        _ ≤ U (y : ℝ) * ‖w‖ + U (y : ℝ) * ‖w‖ := add_le_add (hValue a w y) (hValue b w y)
        _ ≤ (ε / 32) * ‖w‖ + (ε / 32) * ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hUcut _ hyL) (norm_nonneg w))
            (mul_le_mul_of_nonneg_right (hUcut _ hyL) (norm_nonneg w))
        _ ≤ _ := by nlinarith [norm_nonneg w]
    · have hyL' : (y : ℝ) ≤ L := (lt_of_not_ge hyL).le
      have hyN : (y : ℝ) ≤ N := hyL'.trans hLN
      let f := fun a : A => fun s : ℝ =>
        Real.exp (-r a * (s - (y : ℝ))) * CoarseLP.forcing (d a) w s i
      have hInt (a : A) : IntegrableOn (f a) (Ici (y : ℝ)) :=
        (CoarseLPParameterKernel.unstable_value_le (d a) (r a) hη (hηr a)
          (hγd a) (hCd a) w i y).1
      have hIntN (a : A) : IntegrableOn (f a) (Ici N) :=
        (hInt a).mono_set (Ici_subset_Ici.mpr hyN)
      have hTail (a : A) : |∫ s : ℝ in Ici N, f a s| ≤ T * ‖w‖ := by
        have h := (CoarseLPParameterTails.unstable_truncated_tail_bound
          hη (hηr a) (d a).gamma_pos
          (mul_nonneg (d a).C_nonneg (norm_nonneg w))
          (CoarseLP.continuousOn_forcing_coord (d a) w i)
          (fun s hs => CoarseLP.abs_forcing_coord_le (d a) w i s hs)
          y.property hyL' hLN).2
        exact h.trans_eq (by rw [hγd a, hCd a]; dsimp only [T]; ring)
      have hK : ∀ s ∈ Icc (y : ℝ) N,
          ‖Real.exp (r a * ((y : ℝ) - s)) • (d a).R s -
            Real.exp (r b * ((y : ℝ) - s)) • (d b).R s‖ ≤ ρ := by
        intro s hs
        exact (ha ⟨(y : ℝ), s⟩
          ⟨⟨y.property, hyL'⟩, ⟨y.property.trans hs.1, hs.2⟩⟩).le
      have hFD := CoarseLPParameterKernel.interval_difference_le
        (d a) (d b) w i y.property hyN (lam := r a) (nu := r b) hK
      have hFDbound : |(∫ s in (y : ℝ)..N, f a s) - ∫ s in (y : ℝ)..N, f b s| ≤
          (ε / 8) * ‖w‖ := by
        have hRew : ∀ (a : A) (s : ℝ), -r a * (s - (y : ℝ)) = r a * ((y : ℝ) - s) := by
          intro a s; ring
        simpa only [f, hRew] using hFD.trans
          (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (sub_le_sub_left y.property N) hρ.le).trans hFinite)
            (norm_nonneg w))
      have hFTC1 := intervalIntegral.integral_Ici_sub_Ici' (hInt a) (hIntN a)
      have hFTC2 := intervalIntegral.integral_Ici_sub_Ici' (hInt b) (hIntN b)
      have hRepr : -(∫ s : ℝ in Ici (y : ℝ), f a s) -
          -(∫ s : ℝ in Ici (y : ℝ), f b s) =
          (-((∫ s in (y : ℝ)..N, f a s) - ∫ s in (y : ℝ)..N, f b s) -
            (∫ s : ℝ in Ici N, f a s)) + ∫ s : ℝ in Ici N, f b s := by
        linarith only [hFTC1, hFTC2]
      change ‖-(∫ s : ℝ in Ici (y : ℝ), f a s) -
        -(∫ s : ℝ in Ici (y : ℝ), f b s)‖ ≤ _
      rw [Real.norm_eq_abs, hRepr]
      calc
        _ ≤ (|-((∫ s in (y : ℝ)..N, f a s) - ∫ s in (y : ℝ)..N, f b s)| +
            |∫ s : ℝ in Ici N, f a s|) + |∫ s : ℝ in Ici N, f b s| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = (|(∫ s in (y : ℝ)..N, f a s) - ∫ s in (y : ℝ)..N, f b s| +
            |∫ s : ℝ in Ici N, f a s|) + |∫ s : ℝ in Ici N, f b s| := by rw [abs_neg]
        _ ≤ (ε / 8) * ‖w‖ + T * ‖w‖ + T * ‖w‖ :=
          add_le_add (add_le_add hFDbound (hTail a)) (hTail b)
        _ ≤ _ := by nlinarith [norm_nonneg w]
  rw [dist_eq_norm (Lp a) (Lp b)]
  exact hOp.trans_lt (by linarith)

end GiantVortex.CoarseLPUnstableOperatorContinuity

end
