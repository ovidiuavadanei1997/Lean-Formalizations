module

public import GiantVortex.FiniteVariationOfConstants
public import GiantVortex.ExteriorBesselGreenResponse
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Finite and terminal variation of constants for the normalized Bessel
channels. All improper integral limits require genuine absolute convergence. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ModifiedBessel

/-- The normalized radial Wronskian satisfies the same first-order equation
as the determinant of the actual homogeneous mode system. -/
theorem hasDerivAt_normalized_radial_wronskian {R x : ℝ} (hRx : R + x ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / (R + t))
      ((-1 / (R + x)) * (1 / (R + x))) x := by
  convert (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_id x).const_add R) hRx using 1
  · rfl
  · dsimp only [id_eq]
    field_simp [hRx]
    ring

/-- Finite terminal variation for an actual normalized radial solution, with
all derivative chains retained at both ends of the interval. -/
theorem normalized_finite_variation {R Y y T : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) {u v F : ℝ → ℝ} (hR : 0 < R) (hY : 0 ≤ Y)
    (hy : Y ≤ y) (hyT : y ≤ T) (hF : ContinuousOn F (Ici Y))
    (hu : ∀ x ∈ Ici Y, HasDerivWithinAt u (v x) (Ici Y) x)
    (hv : ∀ x ∈ Ici Y, HasDerivWithinAt v
      ((-1 / (R + x)) * v x +
        ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2) * u x + F x) (Ici Y) x) :
    let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g₀ : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
    let f : ℝ → ℝ := fun x => f₀ (R + x)
    let g : ℝ → ℝ := fun x => g₀ (R + x)
    let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
    let gp : ℝ → ℝ := fun x => deriv g₀ (R + x)
    u y = ((R + T) * (u T * gp T - v T * g T)) * f y +
      ((R + T) * (f T * v T - fp T * u T)) * g y +
      ∫ s in y..T, (R + s) * (f y * g s - g y * f s) * F s := by
  intro f₀ g₀ f g fp gp
  have hs : Icc y T ⊆ Ici Y := fun _ hx => hy.trans hx.1
  have hm := translated_normalized_mode_derivatives q ν hR hY
  have hfinite := WronskianCoordinates.finite_variation_of_constants
    (w := fun x => 1 / (R + x)) hyT (hF.mono hs)
    (fun x hx => (hu x (hs hx)).mono hs)
    (fun x hx => (hv x (hs hx)).mono hs)
    (fun x hx => (hm x (hs hx)).1.mono hs)
    (fun x hx => (hm x (hs hx)).2.2.1.mono hs)
    (fun x hx => (hm x (hs hx)).2.1.mono hs)
    (fun x hx => (hm x (hs hx)).2.2.2.1.mono hs)
    (fun x hx => (hasDerivAt_normalized_radial_wronskian
      (add_pos_of_pos_of_nonneg hR (hY.trans (hs hx))).ne').hasDerivWithinAt)
    (fun x hx => one_div_ne_zero (add_pos_of_pos_of_nonneg hR (hY.trans (hs hx))).ne')
    (fun x hx => (hm x (hs hx)).2.2.2.2)
  change u y = ((u T * gp T - v T * g T) / (1 / (R + T))) * f y +
    ((f T * v T - fp T * u T) / (1 / (R + T))) * g y +
    ∫ s in y..T, ((f y * g s - g y * f s) / (1 / (R + s))) * F s at hfinite
  simpa only [div_div_eq_mul_div, div_one, mul_comm, mul_left_comm, mul_assoc] using hfinite

/-- A fixed radial affine factor cannot obstruct positive exponential decay. -/
theorem tendsto_radial_exponential_zero (R : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => (R + x) * Real.exp (-c * x)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun x : ℝ => Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  have h₁ : Tendsto (fun x : ℝ => x * Real.exp (-c * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  simpa only [mul_zero, zero_add, ← add_mul] using (h₀.const_mul R).add h₁

/-- Bounded solution values and first derivatives already kill the growing-mode
Wronskian coordinate. No terminal representation or coefficient vanishing is assumed. -/
theorem normalized_growing_coordinate_tendsto_zero {R Y M : ℝ}
    (q : Ioi (0 : ℝ)) (ν : Fin 2) {u v : ℝ → ℝ}
    (hR : 1 ≤ R) (hY : 0 ≤ Y) (hq4 : (q : ℝ) ≤ 4) (hqR : 1 ≤ (q : ℝ) * R)
    (hb : ∀ x ∈ Ici Y, |u x| ≤ M ∧ |v x| ≤ M) :
    let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let f : ℝ → ℝ := fun x => f₀ (R + x)
    let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
    Tendsto (fun x : Ici Y => (R + (x : ℝ)) *
      (f x * v x - fp x * u x)) atTop (𝓝 0) := by
  intro f₀ f fp
  obtain ⟨D, hD, hbound⟩ := exists_uniform_normalized_mode_envelopes (q : ℝ) q.property
  have hmode (x : ℝ) (hx : x ∈ Ici Y) :
      |f x| ≤ D * Real.exp (-(q : ℝ) * (R + x)) ∧
      |fp x| ≤ D * Real.exp (-(q : ℝ) * (R + x)) := by
    have hRx : 1 ≤ R + x := hR.trans (le_add_of_nonneg_right (hY.trans hx))
    have hqx : 1 ≤ (q : ℝ) * (R + x) := hqR.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hY.trans hx)) q.property.le)
    obtain ⟨h0, hd0, h1, hd1, _⟩ := hbound q
      ⟨R + x, zero_lt_one.trans_le hRx⟩ le_rfl hq4 hqx
    have hdrop : D * Real.exp (-(q : ℝ) * (R + x)) / Real.sqrt (R + x) ≤
        D * Real.exp (-(q : ℝ) * (R + x)) :=
      div_le_self (mul_nonneg hD.le (Real.exp_pos _).le) (Real.one_le_sqrt.mpr hRx)
    have hp : |f x| ≤ D * Real.exp (-(q : ℝ) * (R + x)) / Real.sqrt (R + x) ∧
        |fp x| ≤ D * Real.exp (-(q : ℝ) * (R + x)) / Real.sqrt (R + x) := by
      fin_cases ν
      · simpa only [f₀, f, fp, Fin.val_zero, pow_zero, one_mul] using And.intro h0 hd0
      · simpa only [f₀, f, fp, Fin.val_one, pow_one] using And.intro h1 hd1
    exact ⟨hp.1.trans hdrop, hp.2.trans hdrop⟩
  have hmajor : Tendsto (fun x : ℝ =>
      (2 * D * M * Real.exp (-(q : ℝ) * R)) * ((R + x) * Real.exp (-(q : ℝ) * x)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_radial_exponential_zero R q.property).const_mul
        (2 * D * M * Real.exp (-(q : ℝ) * R))
  apply (tendsto_comp_val_Ici_atTop (a := Y)
    (f := fun x : ℝ => (R + x) * (f x * v x - fp x * u x))).mpr
  refine squeeze_zero_norm' ?_ hmajor
  filter_upwards [eventually_ge_atTop Y] with x hx
  have hRx : 0 < R + x := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hR) (hY.trans hx)
  have hp := hmode x hx
  have hu := hb x hx
  have hprod₀ := mul_le_mul hp.1 hu.2 (abs_nonneg _) (mul_nonneg hD.le (Real.exp_pos _).le)
  have hprod₁ := mul_le_mul hp.2 hu.1 (abs_nonneg _) (mul_nonneg hD.le (Real.exp_pos _).le)
  calc
    ‖(R + x) * (f x * v x - fp x * u x)‖ =
        (R + x) * |f x * v x - fp x * u x| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hRx]
    _ ≤ (R + x) * (|f x * v x| + |fp x * u x|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hRx.le
    _ ≤ (R + x) * (D * Real.exp (-(q : ℝ) * (R + x)) * M +
        D * Real.exp (-(q : ℝ) * (R + x)) * M) := by
      simpa only [abs_mul] using mul_le_mul_of_nonneg_left (add_le_add hprod₀ hprod₁) hRx.le
    _ = _ := by
      rw [show -(q : ℝ) * (R + x) = -(q : ℝ) * R + -(q : ℝ) * x by ring, Real.exp_add]
      ring

/-- Absolute forcing convergence and actual finite variation give the terminal
formula. Boundedness eliminates the growing mode internally. The prescribed
limit is the genuine Wronskian coordinate of the solution. -/
theorem normalized_terminal_variation {R Y M c A : ℝ} (q : Ioi (0 : ℝ))
    (ν : Fin 2) {u v F : ℝ → ℝ} (hR : 1 ≤ R) (hY : 0 ≤ Y)
    (hq4 : (q : ℝ) ≤ 4) (hqR : 1 ≤ (q : ℝ) * R) (hc : 0 < c) (hA : 0 ≤ A)
    (hF : ContinuousOn F (Ici Y))
    (hFb : ∀ t ∈ Ici Y, |F t| ≤ A * Real.exp (-((q : ℝ) + c) * t))
    (hu : ∀ x ∈ Ici Y, HasDerivWithinAt u (v x) (Ici Y) x)
    (hv : ∀ x ∈ Ici Y, HasDerivWithinAt v
      ((-1 / (R + x)) * v x +
        ((q : ℝ) ^ 2 + (ν.val : ℝ) ^ 2 / (R + x) ^ 2) * u x + F x) (Ici Y) x)
    (hb : ∀ x ∈ Ici Y, |u x| ≤ M ∧ |v x| ≤ M) :
    let f₀ : ℝ → ℝ := fun z => ∫ t in Ioi (0 : ℝ),
      Real.cosh t ^ ν.val * Real.exp (-((q : ℝ) * z) * Real.cosh t)
    let g₀ : ℝ → ℝ := fun z => I ν.val ((q : ℝ) * z)
    let f : ℝ → ℝ := fun x => f₀ (R + x)
    let g : ℝ → ℝ := fun x => g₀ (R + x)
    let gp : ℝ → ℝ := fun x => deriv g₀ (R + x)
    ∀ B : ℝ, Tendsto (fun x : Ici Y => (R + (x : ℝ)) *
      (u x * gp x - v x * g x)) atTop (𝓝 B) →
    ∀ y : ℝ, Y ≤ y →
      IntegrableOn (fun s => (R + s) * (f y * g s - g y * f s) * F s) (Ici y) ∧
      u y = B * f y + ∫ s in Ici y, (R + s) * (f y * g s - g y * f s) * F s := by
  intro f₀ g₀ f g gp B hcoef y hy
  let fp : ℝ → ℝ := fun x => deriv f₀ (R + x)
  have hgi : IntegrableOn (fun s => (R + s) * (f y * g s - g y * f s) * F s) (Ici y) :=
    (normalized_green_response_integral q ν hR hY hqR hc hA hF hFb y hy).1
  refine ⟨hgi, ?_⟩
  have hcoeff : Tendsto (fun T : ℝ => (R + T) *
      (u T * gp T - v T * g T)) atTop (𝓝 B) := tendsto_comp_val_Ici_atTop.mp hcoef
  have hzero : Tendsto (fun T : ℝ => (R + T) *
      (f T * v T - fp T * u T)) atTop (𝓝 0) :=
    tendsto_comp_val_Ici_atTop.mp
      (normalized_growing_coordinate_tendsto_zero q ν hR hY hq4 hqR hb)
  have hint : Tendsto (fun T : ℝ =>
      ∫ s in y..T, (R + s) * (f y * g s - g y * f s) * F s)
      atTop (𝓝 (∫ s in Ici y, (R + s) * (f y * g s - g y * f s) * F s)) := by
    simpa only [id_eq, integral_Ici_eq_integral_Ioi] using
      intervalIntegral_tendsto_integral_Ioi y (hgi.mono_set Ioi_subset_Ici_self) tendsto_id
  have ht := ((hcoeff.mul_const (f y)).add (hzero.mul_const (g y))).add hint
  have hconst : Tendsto (fun _ : ℝ => u y) atTop
      (𝓝 (B * f y + ∫ s in Ici y, (R + s) * (f y * g s - g y * f s) * F s)) := by
    have ht' : Tendsto (fun T : ℝ =>
        ((R + T) * (u T * gp T - v T * g T)) * f y +
        ((R + T) * (f T * v T - fp T * u T)) * g y +
        ∫ s in y..T, (R + s) * (f y * g s - g y * f s) * F s)
        atTop (𝓝 (B * f y + ∫ s in Ici y,
          (R + s) * (f y * g s - g y * f s) * F s)) := by
      simpa only [zero_mul, add_zero] using ht
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop y] with T hT
    exact (normalized_finite_variation q ν (zero_lt_one.trans_le hR) hY hy hT hF hu hv).symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end GiantVortex.ModifiedBessel
end
