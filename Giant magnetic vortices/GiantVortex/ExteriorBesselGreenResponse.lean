module

public import GiantVortex.ExteriorBesselScaledModes
public import GiantVortex.ExteriorBesselModeTails
public import GiantVortex.ForwardGreenWeightedJet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Actual translated Bessel Green responses, including the closed cutoff. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

/-- Translation preserves the actual normalized mode equations and their
Wronskian, with no change in the absolute exponential weight coordinate. -/
theorem translated_normalized_mode_derivatives {R Y : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) (hR : 0 < R) (hY : 0 ≤ Y) :
    let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g₀ : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
    let f : ℝ → ℝ := fun x => f₀ (R + x)
    let g : ℝ → ℝ := fun x => g₀ (R + x)
    let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
    let gp : ℝ → ℝ := fun x => deriv g₀ (R + x)
    let P : ℝ → ℝ := fun x => -1 / (R + x)
    let Q : ℝ → ℝ := fun x => (q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2
    ∀ x ∈ Ici Y,
      HasDerivWithinAt f (fp x) (Ici Y) x ∧
      HasDerivWithinAt g (gp x) (Ici Y) x ∧
      HasDerivWithinAt fp (P x * fp x + Q x * f x) (Ici Y) x ∧
      HasDerivWithinAt gp (P x * gp x + Q x * g x) (Ici Y) x ∧
      f x * gp x - fp x * g x = 1 / (R + x) := by
  intro f₀ g₀ f g fp gp P Q x hx
  have hu : 0 < R + x := add_pos_of_pos_of_nonneg hR (hY.trans hx)
  have hshift : HasDerivAt (fun z : ℝ => R + z) 1 x :=
    (hasDerivAt_id x).const_add R
  have hf₀ : DifferentiableAt ℝ f₀ (R + x) :=
    ((HyperbolicLaplace.hasDerivAt_moment (mul_pos q.property hu) ν.val).comp
      (R + x) ((hasDerivAt_id (R + x)).const_mul (q : ℝ))).differentiableAt
  have hg₀ : DifferentiableAt ℝ g₀ (R + x) :=
    ((hasDerivAt_I ν.val ((q : ℝ) * (R + x))).comp
      (R + x) ((hasDerivAt_id (R + x)).const_mul (q : ℝ))).differentiableAt
  have hdf : HasDerivWithinAt f (fp x) (Ici Y) x := by
    simpa only [mul_one, Function.comp_def, f, fp] using
      (hf₀.hasDerivAt.comp x hshift).hasDerivWithinAt
  have hdg : HasDerivWithinAt g (gp x) (Ici Y) x := by
    simpa only [mul_one, Function.comp_def, g, gp] using
      (hg₀.hasDerivAt.comp x hshift).hasDerivWithinAt
  refine ⟨hdf, hdg, ?_, ?_, ?_⟩
  · have hf₂ : HasDerivAt (deriv f₀) (P x * fp x + Q x * f x) (R + x) := by
      fin_cases ν
      · simpa only [f₀, f, fp, P, Q, Fin.val_zero, Nat.cast_zero, pow_zero, one_mul,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] using
          hasDerivAt_deriv_scaled_k0 q ⟨R + x, hu⟩
      · simpa only [f₀, f, fp, P, Q, Fin.val_one, Nat.cast_one, pow_one, one_pow] using
          hasDerivAt_deriv_normalized_k1 q ⟨R + x, hu⟩
    simpa only [mul_one, Function.comp_def, fp] using
      (hf₂.comp x hshift).hasDerivWithinAt
  · have hg₂ : HasDerivAt (deriv g₀) (P x * gp x + Q x * g x) (R + x) := by
      fin_cases ν
      · simpa only [g₀, g, gp, P, Q, Fin.val_zero, Nat.cast_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] using
          hasDerivAt_deriv_scaled_i0 q ⟨R + x, hu⟩
      · simpa only [g₀, g, gp, P, Q, Fin.val_one, Nat.cast_one, one_pow] using
          hasDerivAt_deriv_normalized_i1 q ⟨R + x, hu⟩
    simpa only [mul_one, Function.comp_def, gp] using
      (hg₂.comp x hshift).hasDerivWithinAt
  · fin_cases ν
    · simpa only [f₀, g₀, f, g, fp, gp, pow_zero, one_mul] using
        normalized_wronskian_zero q ⟨R + x, hu⟩
    · simpa only [f₀, g₀, f, g, fp, gp, pow_one] using
        normalized_wronskian_one q ⟨R + x, hu⟩

/-- Separate mode convergence and the actual mode equations construct the
two response derivatives; the second is continuous by its inhomogeneous equation. -/
theorem normalized_green_response_derivatives {R Y c A : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) {F : ℝ → ℝ} (hR : 1 ≤ R) (hY : 0 ≤ Y)
    (hqR : 1 ≤ (q : ℝ) * R) (hc : 0 < c) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici Y))
    (hFb : ∀ t ∈ Ici Y, |F t| ≤ A * Real.exp (-((q : ℝ) + c) * t)) :
    let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g₀ : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
    let f : ℝ → ℝ := fun x => f₀ (R + x)
    let g : ℝ → ℝ := fun x => g₀ (R + x)
    let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
    let gp : ℝ → ℝ := fun x => deriv g₀ (R + x)
    let a : ℝ → ℝ := fun t => (R + t) * g t * F t
    let b : ℝ → ℝ := fun t => (R + t) * f t * F t
    let P : ℝ → ℝ := fun x => -1 / (R + x)
    let Q : ℝ → ℝ := fun x => (q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2
    let U₀ : ℝ → ℝ := fun x => f x * (∫ t in Ici x, a t) - g x * (∫ t in Ici x, b t)
    let U₁ : ℝ → ℝ := fun x => fp x * (∫ t in Ici x, a t) - gp x * (∫ t in Ici x, b t)
    let U₂ : ℝ → ℝ := fun x => P x * U₁ x + Q x * U₀ x + F x
    (∀ x ∈ Ici Y, HasDerivWithinAt U₀ (U₁ x) (Ici Y) x) ∧
      (∀ x ∈ Ici Y, HasDerivWithinAt U₁ (U₂ x) (Ici Y) x) ∧
      ContinuousOn U₂ (Ici Y) := by
  intro f₀ g₀ f g fp gp a b P Q U₀ U₁ U₂
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hpos : ∀ x ∈ Ici Y, 0 < R + x := fun x hx =>
    add_pos_of_pos_of_nonneg hRp (hY.trans hx)
  have hdata := translated_normalized_mode_derivatives q ν hRp hY
  obtain ⟨hib, hia⟩ := normalized_mode_tails_integrable q ν hR hY hqR hc hA hF hFb
  obtain ⟨hcf, hcg⟩ := normalized_modes_continuousOn q ν hRp hY
  have ha : ContinuousOn a (Ici Y) :=
    ((continuous_const.add continuous_id).continuousOn.mul hcg).mul hF
  have hb : ContinuousOn b (Ici Y) :=
    ((continuous_const.add continuous_id).continuousOn.mul hcf).mul hF
  have haF : ∀ x ∈ Ici Y, a x = g x * F x / (1 / (R + x)) := by
    intro x _
    dsimp only [a]
    rw [one_div, div_inv_eq_mul]
    ring
  have hbF : ∀ x ∈ Ici Y, b x = f x * F x / (1 / (R + x)) := by
    intro x _
    dsimp only [b]
    rw [one_div, div_inv_eq_mul]
    ring
  have hP : ContinuousOn P (Ici Y) :=
    continuousOn_const.div (continuous_const.add continuous_id).continuousOn
      (fun x hx => (hpos x hx).ne')
  have hQ : ContinuousOn Q (Ici Y) :=
    continuousOn_const.add (continuousOn_const.div
      ((continuous_const.add continuous_id).continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (hpos x hx).ne'))
  exact ForwardTailGreen.response_derivative_chain
    (fun x hx => (hdata x hx).1) (fun x hx => (hdata x hx).2.1)
    (fun x hx => (hdata x hx).2.2.1) (fun x hx => (hdata x hx).2.2.2.1)
    ha hb hia hib haF hbF (fun x hx => (hdata x hx).2.2.2.2)
    (fun x hx => one_div_ne_zero (hpos x hx).ne') hP hQ hF

/-- Both translated Green rows have one radius-independent envelope. -/
theorem exists_uniform_translated_green_rows (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ioi (0 : ℝ), ρ ≤ (q : ℝ) → (q : ℝ) ≤ 4 →
      ∀ R y t : ℝ, 1 ≤ R → 0 ≤ y → y ≤ t → 1 ≤ (q : ℝ) * R →
      ∀ ν : Fin 2,
      let f : ℝ → ℝ := fun z => ∫ s in Ioi (0 : ℝ),
        Real.cosh s ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh s)
      let g : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
      |(R + t) * (f (R + y) * g (R + t) - g (R + y) * f (R + t))| ≤
        C * (1 + t - y) * Real.exp ((q : ℝ) * (t - y)) ∧
      |(R + t) * (deriv f (R + y) * g (R + t) - deriv g (R + y) * f (R + t))| ≤
        C * (1 + t - y) * Real.exp ((q : ℝ) * (t - y)) := by
  obtain ⟨D, hD, hbound⟩ := exists_uniform_normalized_mode_envelopes ρ hρ
  refine ⟨2 * D ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hD), ?_⟩
  intro q hq hq4 R y t hR hy hyt hqR ν f g
  have hv1 (v : ℝ) (hv : 0 ≤ v) : 1 ≤ R + v :=
    hR.trans (le_add_of_nonneg_right hv)
  have harg (v : ℝ) (hv : 0 ≤ v) : 1 ≤ (q : ℝ) * (R + v) :=
    hqR.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) q.property.le)
  have hb (v : ℝ) (hv : 0 ≤ v) :
      |f (R + v)| ≤ D * Real.exp (-(q : ℝ) * (R + v)) / Real.sqrt (R + v) ∧
      |deriv f (R + v)| ≤ D * Real.exp (-(q : ℝ) * (R + v)) / Real.sqrt (R + v) ∧
      |g (R + v)| ≤ D * Real.exp ((q : ℝ) * (R + v)) / Real.sqrt (R + v) ∧
      |deriv g (R + v)| ≤ D * Real.exp ((q : ℝ) * (R + v)) / Real.sqrt (R + v) := by
    obtain ⟨h0, hd0, h1, hd1, hI⟩ := hbound q
      ⟨R + v, zero_lt_one.trans_le (hv1 v hv)⟩ hq hq4 (harg v hv)
    fin_cases ν
    · simpa only [f, g, pow_zero, one_mul] using ⟨h0, hd0, hI 0⟩
    · simpa only [f, g, pow_one] using ⟨h1, hd1, hI 1⟩
  obtain ⟨hfy, hdfy, hgy, hdgy⟩ := hb y hy
  obtain ⟨hft, _, hgt, _⟩ := hb t (hy.trans hyt)
  have hrow₀ := RadialKernelEnvelope.forward_numerator_affine_bound (hv1 y hy)
    (add_le_add le_rfl hyt) q.property.le hD.le hfy hgy hft hgt
  have hrow₁ := RadialKernelEnvelope.forward_numerator_affine_bound (hv1 y hy)
    (add_le_add le_rfl hyt) q.property.le hD.le hdfy hdgy hft hgt
  rw [show 1 + (R + t) - (R + y) = 1 + t - y by ring,
    show (R + t) - (R + y) = t - y by ring] at hrow₀ hrow₁
  exact ⟨hrow₀, hrow₁⟩

/-- The first two Green rows and the inhomogeneous equation give a uniform
weighted bound on the actual three response jets in the translated coordinate. -/
theorem exists_uniform_green_response_jet_bound (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Ioi (0 : ℝ), ρ ≤ (q : ℝ) → (q : ℝ) ≤ 4 →
      ∀ R Y A : ℝ, 1 ≤ R → 0 ≤ Y → 1 ≤ (q : ℝ) * R → 0 ≤ A →
      ∀ ν : Fin 2, ∀ F : ℝ → ℝ, ContinuousOn F (Ici Y) →
      (∀ t ∈ Ici Y, |F t| ≤ A * Real.exp (-((q : ℝ) + ρ) * t)) →
      let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
      let g₀ : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
      let f : ℝ → ℝ := fun x => f₀ (R + x)
      let g : ℝ → ℝ := fun x => g₀ (R + x)
      let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
      let gp : ℝ → ℝ := fun x => deriv g₀ (R + x)
      let a : ℝ → ℝ := fun t => (R + t) * g t * F t
      let b : ℝ → ℝ := fun t => (R + t) * f t * F t
      let P : ℝ → ℝ := fun x => -1 / (R + x)
      let Q : ℝ → ℝ := fun x => (q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2
      let U₀ : ℝ → ℝ := fun x => f x * (∫ t in Ici x, a t) - g x * (∫ t in Ici x, b t)
      let U₁ : ℝ → ℝ := fun x => fp x * (∫ t in Ici x, a t) - gp x * (∫ t in Ici x, b t)
      let U₂ : ℝ → ℝ := fun x => P x * U₁ x + Q x * U₀ x + F x
      ∀ x ∈ Ici Y, Real.exp ((q : ℝ) * x) * (|U₀ x| + |U₁ x| + |U₂ x|) ≤
        C * A * Real.exp (-ρ * x) := by
  obtain ⟨CK, hCK, hrows⟩ := exists_uniform_translated_green_rows ρ hρ
  let M : ℝ := 1 / ρ + 1 / ρ ^ 2
  have hM : 0 < M := add_pos (one_div_pos.mpr hρ)
    (one_div_pos.mpr (sq_pos_of_pos hρ))
  refine ⟨20 * CK * M + 1, add_pos (mul_pos (mul_pos (by norm_num) hCK) hM)
    zero_lt_one, ?_⟩
  intro q hq hq4 R Y A hR hY hqR hA ν F hF hFb f₀ g₀ f g fp gp a b P Q U₀ U₁ U₂ x hx
  have hx₀ : 0 ≤ x := hY.trans hx
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hpos : ∀ t ∈ Ici Y, 0 < R + t := fun t ht =>
    add_pos_of_pos_of_nonneg hRp (hY.trans ht)
  obtain ⟨hib, hia⟩ := normalized_mode_tails_integrable q ν hR hY hqR hρ hA hF hFb
  obtain ⟨hcf, hcg⟩ := normalized_modes_continuousOn q ν hRp hY
  have haF : ∀ t ∈ Ici Y, a t = g t * F t / (1 / (R + t)) := by
    intro t _
    dsimp only [a]
    rw [one_div, div_inv_eq_mul]
    ring
  have hbF : ∀ t ∈ Ici Y, b t = f t * F t / (1 / (R + t)) := by
    intro t _
    dsimp only [b]
    rw [one_div, div_inv_eq_mul]
    ring
  have hK (α δ : ℝ) :
      ContinuousOn (fun t => (α * g t - δ * f t) / (1 / (R + t))) (Ici x) := by
    have hsub : Ici x ⊆ Ici Y := Ici_subset_Ici.mpr hx
    exact ((continuousOn_const.mul (hcg.mono hsub)).sub
      (continuousOn_const.mul (hcf.mono hsub))).div
      (continuousOn_const.div (continuous_const.add continuous_id).continuousOn
        (fun t ht => (hpos t (hx.trans ht)).ne'))
      (fun t ht => one_div_ne_zero (hpos t (hx.trans ht)).ne')
  have hlinear (α δ : ℝ)
      (hb : ∀ t ∈ Ici x, |(α * g t - δ * f t) / (1 / (R + t))| ≤
        CK * (1 + t - x) * Real.exp ((q : ℝ) * (t - x))) :
      Real.exp ((q : ℝ) * x) * |α * (∫ t in Ici x, a t) - δ * (∫ t in Ici x, b t)| ≤
        CK * A * M * Real.exp (-ρ * x) :=
    ForwardTailGreen.linear_tail_weighted_bound hρ hx₀ hCK.le hA
      hia hib haF hbF hx (hK α δ) hF hb hFb
  have h₀ : Real.exp ((q : ℝ) * x) * |U₀ x| ≤ CK * A * M * Real.exp (-ρ * x) := by
    apply hlinear (f x) (g x)
    intro t ht
    rw [one_div, div_inv_eq_mul, mul_comm _ (R + t)]
    exact (hrows q hq hq4 R x t hR hx₀ ht hqR ν).1
  have h₁ : Real.exp ((q : ℝ) * x) * |U₁ x| ≤ CK * A * M * Real.exp (-ρ * x) := by
    apply hlinear (fp x) (gp x)
    intro t ht
    rw [one_div, div_inv_eq_mul, mul_comm _ (R + t)]
    exact (hrows q hq hq4 R x t hR hx₀ ht hqR ν).2
  have hu1 : 1 ≤ R + x := hR.trans (le_add_of_nonneg_right hx₀)
  have hP : |P x| ≤ 1 := by
    change |-1 / (R + x)| ≤ 1
    rw [abs_div, abs_neg, abs_one, abs_of_pos (hpos x hx)]
    exact div_le_self zero_le_one hu1
  have hν : (ν.val : ℝ) ^ 2 ≤ 1 := by fin_cases ν <;> norm_num
  have hq2 : (q : ℝ) ^ 2 ≤ 16 := by
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using
      pow_le_pow_left₀ q.property.le hq4 2
  have hdenom : 1 ≤ (R + x) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hu1 2
  have hνquot := (div_le_self (sq_nonneg (ν.val : ℝ)) hdenom).trans hν
  have hQ : |Q x| ≤ 17 := by
    change |(q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2| ≤ 17
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _)
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
    linarith only [hq2, hνquot]
  have hforcing : Real.exp ((q : ℝ) * x) * |F x| ≤ A * Real.exp (-ρ * x) := by
    calc
      _ ≤ Real.exp ((q : ℝ) * x) * (A * Real.exp (-((q : ℝ) + ρ) * x)) :=
        mul_le_mul_of_nonneg_left (hFb x hx) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  calc
    _ ≤ (2 + 1 + 17) * (CK * A * M * Real.exp (-ρ * x)) + A * Real.exp (-ρ * x) :=
      ForwardTailGreen.weighted_inhomogeneous_jet_bound (Real.exp_pos _).le
        hP hQ h₀ h₁ hforcing
    _ = _ := by ring

/-- The two-tail response equals the actual integrable normalized forward kernel. -/
theorem normalized_green_response_integral {R Y c A : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) {F : ℝ → ℝ} (hR : 1 ≤ R) (hY : 0 ≤ Y)
    (hqR : 1 ≤ (q : ℝ) * R) (hc : 0 < c) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici Y))
    (hFb : ∀ t ∈ Ici Y, |F t| ≤ A * Real.exp (-((q : ℝ) + c) * t)) :
    let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * (R + z)) * Real.cosh t)
    let g : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * (R + z))
    let a : ℝ → ℝ := fun t => (R + t) * g t * F t
    let b : ℝ → ℝ := fun t => (R + t) * f t * F t
    ∀ x ∈ Ici Y,
      IntegrableOn (fun t => (R + t) * (f x * g t - g x * f t) * F t) (Ici x) ∧
      f x * (∫ t in Ici x, a t) - g x * (∫ t in Ici x, b t) =
        ∫ t in Ici x, (R + t) * (f x * g t - g x * f t) * F t := by
  intro f g a b x hx
  obtain ⟨hib, hia⟩ := normalized_mode_tails_integrable q ν hR hY hqR hc hA hF hFb
  have haF : ∀ t ∈ Ici Y, a t = g t * F t / (1 / (R + t)) := by
    intro t _
    dsimp only [a]
    rw [one_div, div_inv_eq_mul]
    ring
  have hbF : ∀ t ∈ Ici Y, b t = f t * F t / (1 / (R + t)) := by
    intro t _
    dsimp only [b]
    rw [one_div, div_inv_eq_mul]
    ring
  have h := ForwardTailGreen.linear_tail_as_integral (α := f x) (δ := g x)
    hia hib haF hbF hx
  have hker : (fun t => ((f x * g t - g x * f t) / (1 / (R + t))) * F t) =
      (fun t => (R + t) * (f x * g t - g x * f t) * F t) := by
    funext t
    rw [one_div, div_inv_eq_mul]
    ring
  rw [hker] at h
  exact h

end GiantVortex.ModifiedBessel
end
