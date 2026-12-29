module

public import GiantVortex.ModifiedBesselKBounds
public import GiantVortex.ModifiedBesselIBounds
public import GiantVortex.ForwardGreenKernelEnvelope
public import GiantVortex.ModifiedBesselGreenKernels
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Uniform sharp mode envelopes on a positive compact rate interval. -/

public section
open Set MeasureTheory
namespace GiantVortex.ModifiedBessel

/-- A fixed positive lower rate controls the square-root denominator uniformly. -/
theorem rate_envelope_mono {ρ q u C e : ℝ} (hρ : 0 < ρ) (hu : 0 < u)
    (hρq : ρ ≤ q) (hC : 0 ≤ C) :
    C * Real.exp e / Real.sqrt (q * u) ≤
      (C / Real.sqrt ρ) * Real.exp e / Real.sqrt u := by
  rw [Real.sqrt_mul (hρ.le.trans hρq)]
  calc
    C * Real.exp e / (Real.sqrt q * Real.sqrt u) ≤
        C * Real.exp e / (Real.sqrt ρ * Real.sqrt u) :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Real.exp_pos _).le)
        (mul_pos (Real.sqrt_pos.mpr hρ) (Real.sqrt_pos.mpr hu))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hρq) (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- The admitted sharp Bessel estimates share a constant above a fixed positive rate. -/
theorem exists_uniform_rate_mode_envelopes (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ D : ℝ, 0 < D ∧ ∀ q u : Ioi (0 : ℝ), ρ ≤ (q : ℝ) →
      1 ≤ (q : ℝ) * (u : ℝ) →
      let x : Ioi (0 : ℝ) := ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩
      let M0 : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ), Real.exp (-z * Real.cosh t)
      let M1 : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
        Real.cosh t * Real.exp (-z * Real.cosh t)
      |K 0 x| ≤ D * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        |K 1 x| ≤ D * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        |deriv M0 x| ≤ D * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        |deriv M1 x| ≤ D * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        ∀ ν : ℕ, |I ν x| + |deriv (I ν) x| ≤
          D * Real.exp ((q : ℝ) * (u : ℝ)) / Real.sqrt u := by
  obtain ⟨CK, hCK, hK⟩ := exists_K_zero_one_first_bounds
  obtain ⟨CI, hCI, hI⟩ := exists_uniform_I_growth_bound
  refine ⟨(CK + CI) / Real.sqrt ρ, div_pos (add_pos hCK hCI)
    (Real.sqrt_pos.mpr hρ), ?_⟩
  intro q u hq hu
  dsimp only
  have hscale : ∀ c e : ℝ, c ≤ CK + CI →
      c * Real.exp e / Real.sqrt ((q : ℝ) * (u : ℝ)) ≤
        ((CK + CI) / Real.sqrt ρ) * Real.exp e / Real.sqrt u := by
    intro c e hc
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) (Real.sqrt_nonneg _)).trans
      (rate_envelope_mono hρ u.property hq (add_pos hCK hCI).le)
  obtain ⟨h0, h1, hd0, hd1⟩ := hK
    ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩ hu
  have hdecay := hscale CK (-((q : ℝ) * (u : ℝ))) (le_add_of_nonneg_right hCI.le)
  conv_rhs at hdecay => rw [← neg_mul]
  refine ⟨h0.trans hdecay, h1.trans hdecay, hd0.trans hdecay, hd1.trans hdecay, ?_⟩
  intro ν
  exact (hI ν ((q : ℝ) * (u : ℝ)) hu).trans
    (hscale CI ((q : ℝ) * (u : ℝ)) (le_add_of_nonneg_left hCK.le))

/-- Rate scaling of a genuine first derivative costs only the upper rate bound. -/
theorem scaled_first_derivative_bound {q u D e : ℝ} {f : ℝ → ℝ}
    (hq : 0 ≤ q) (hq4 : q ≤ 4) (hf : DifferentiableAt ℝ f (q * u))
    (hb : |deriv f (q * u)| ≤ D * Real.exp e / Real.sqrt u) :
    |deriv (fun z => f (q * z)) u| ≤ (4 * D) * Real.exp e / Real.sqrt u := by
  have hd := hf.hasDerivAt.comp u ((hasDerivAt_id u).const_mul q)
  have hdf : deriv (fun z => f (q * z)) u = deriv f (q * u) * q := by
    simpa only [Function.comp_def, mul_one] using hd.deriv
  rw [hdf, abs_mul, abs_of_nonneg hq]
  calc
    |deriv f (q * u)| * q ≤ (D * Real.exp e / Real.sqrt u) * 4 :=
      mul_le_mul hb hq4 hq ((abs_nonneg _).trans hb)
    _ = _ := by ring

/-- Value and actual first-derivative envelopes for both normalized radial channels. -/
theorem exists_uniform_normalized_mode_envelopes (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q u : Ioi (0 : ℝ), ρ ≤ (q : ℝ) → (q : ℝ) ≤ 4 →
      1 ≤ (q : ℝ) * (u : ℝ) →
      let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
        Real.exp (-((q : ℝ) * z) * Real.cosh t)
      let f₁ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
        Real.cosh t * Real.exp (-((q : ℝ) * z) * Real.cosh t)
      |f₀ u| ≤ C * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        |deriv f₀ u| ≤ C * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        |f₁ u| ≤ C * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        |deriv f₁ u| ≤ C * Real.exp (-(q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
        ∀ ν : ℕ, |I ν ((q : ℝ) * (u : ℝ))| ≤
          C * Real.exp ((q : ℝ) * (u : ℝ)) / Real.sqrt u ∧
          |deriv (fun z => I ν ((q : ℝ) * z)) u| ≤
            C * Real.exp ((q : ℝ) * (u : ℝ)) / Real.sqrt u := by
  obtain ⟨D, hD, hbound⟩ := exists_uniform_rate_mode_envelopes ρ hρ
  refine ⟨4 * D, mul_pos (by norm_num) hD, ?_⟩
  intro q u hq hq4 hu
  dsimp only
  obtain ⟨h0, h1, hd0, hd1, hI⟩ := hbound q u hq hu
  have hraise : ∀ e : ℝ, D * Real.exp e / Real.sqrt u ≤
      (4 * D) * Real.exp e / Real.sqrt u := fun e =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hD] : D ≤ 4 * D) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [K_zero_eq_integral] using h0.trans (hraise _)
  · exact scaled_first_derivative_bound q.property.le hq4
      (hasDerivAt_integral_K_zero
        ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩).differentiableAt hd0
  · simpa only [K_one_eq_integral] using h1.trans (hraise _)
  · exact scaled_first_derivative_bound q.property.le hq4
      (hasDerivAt_integral_K_one
        ⟨(q : ℝ) * (u : ℝ), mul_pos q.property u.property⟩).differentiableAt hd1
  · intro ν
    refine ⟨((le_add_of_nonneg_right (abs_nonneg _)).trans (hI ν)).trans (hraise _), ?_⟩
    exact scaled_first_derivative_bound q.property.le hq4
      (hasDerivAt_I ν ((q : ℝ) * (u : ℝ))).differentiableAt
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hI ν))

/-- The literal normalized kernels and their first derivatives have common
affine exponential envelopes for the two Bessel orders. -/
theorem exists_uniform_normalized_kernel_envelopes (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q u s : Ioi (0 : ℝ), ρ ≤ (q : ℝ) → (q : ℝ) ≤ 4 →
      1 ≤ (u : ℝ) → (u : ℝ) ≤ (s : ℝ) → 1 ≤ (q : ℝ) * (u : ℝ) →
      ∀ ν : Fin 2,
      let f : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
      let g : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
      let G : ℝ → ℝ := fun z => (s : ℝ) * (f z * g s - g z * f s)
      |G u| ≤ C * (1 + (s : ℝ) - (u : ℝ)) *
        Real.exp ((q : ℝ) * ((s : ℝ) - (u : ℝ))) ∧
      |deriv G u| ≤ C * (1 + (s : ℝ) - (u : ℝ)) *
        Real.exp ((q : ℝ) * ((s : ℝ) - (u : ℝ))) := by
  obtain ⟨D, hD, hbound⟩ := exists_uniform_normalized_mode_envelopes ρ hρ
  refine ⟨2 * D ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hD), ?_⟩
  intro q u s hq hq4 hu hus hqu ν f g G
  have hb (v : Ioi (0 : ℝ)) (hv : 1 ≤ (q : ℝ) * (v : ℝ)) :
      |f v| ≤ D * Real.exp (-(q : ℝ) * (v : ℝ)) / Real.sqrt v ∧
      |deriv f v| ≤ D * Real.exp (-(q : ℝ) * (v : ℝ)) / Real.sqrt v ∧
      |g v| ≤ D * Real.exp ((q : ℝ) * (v : ℝ)) / Real.sqrt v ∧
      |deriv g v| ≤ D * Real.exp ((q : ℝ) * (v : ℝ)) / Real.sqrt v := by
    obtain ⟨h0, hd0, h1, hd1, hI⟩ := hbound q v hq hq4 hv
    fin_cases ν
    · simpa only [f, g, pow_zero, one_mul] using ⟨h0, hd0, hI 0⟩
    · simpa only [f, g, pow_one] using ⟨h1, hd1, hI 1⟩
  obtain ⟨hfu, hdfu, hgu, hdgu⟩ := hb u hqu
  obtain ⟨hfs, _, hgs, _⟩ := hb s
    (hqu.trans (mul_le_mul_of_nonneg_left hus q.property.le))
  have hf : DifferentiableAt ℝ f (u : ℝ) :=
    ((HyperbolicLaplace.hasDerivAt_moment (mul_pos q.property u.property) ν.val).comp
      (u : ℝ) ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ))).differentiableAt
  have hg : DifferentiableAt ℝ g (u : ℝ) :=
    ((hasDerivAt_I ν.val ((q : ℝ) * (u : ℝ))).comp
      (u : ℝ) ((hasDerivAt_id (u : ℝ)).const_mul (q : ℝ))).differentiableAt
  exact ⟨RadialKernelEnvelope.forward_numerator_affine_bound hu hus q.property.le
      hD.le hfu hgu hfs hgs,
    RadialKernelEnvelope.forward_kernel_derivative_bound hu hus q.property.le
      hD.le hf hg hdfu hdgu hfs hgs⟩

/-- The literal quotient kernels are the values of the integral representatives
controlled above; the magnetic kernel has exactly the manuscript normalization. -/
theorem exists_uniform_green_quotient_envelopes (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q u s : Ioi (0 : ℝ), ρ ≤ (q : ℝ) → (q : ℝ) ≤ 4 →
      1 ≤ (u : ℝ) → (u : ℝ) ≤ (s : ℝ) → 1 ≤ (q : ℝ) * (u : ℝ) →
      |normalizedMagneticGreenQuotient q u s| ≤
        C * (1 + (s : ℝ) - (u : ℝ)) * Real.exp ((q : ℝ) * ((s : ℝ) - (u : ℝ))) ∧
      |scalarGreenQuotient q u s| ≤
        C * (1 + (s : ℝ) - (u : ℝ)) * Real.exp ((q : ℝ) * ((s : ℝ) - (u : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_normalized_kernel_envelopes ρ hρ
  refine ⟨C, hC, ?_⟩
  intro q u s hq hq4 hu hus hqu
  constructor
  · rw [normalizedMagneticGreenQuotient_eq, K_one_eq_integral, K_one_eq_integral]
    simpa only [Fin.val_one, pow_one] using (hbound q u s hq hq4 hu hus hqu 1).1
  · rw [scalarGreenQuotient_eq, K_zero_eq_integral, K_zero_eq_integral]
    simpa only [Fin.val_zero, pow_zero, one_mul] using (hbound q u s hq hq4 hu hus hqu 0).1

end GiantVortex.ModifiedBessel
end
