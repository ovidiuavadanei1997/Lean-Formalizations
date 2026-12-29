module

public import GiantVortex.CoreWKBRadiusFactor
public import GiantVortex.CoreWKBSymbolFactor
public import GiantVortex.CoreWKBActionFactor
public import GiantVortex.CoreWKBProductCalculus
public import GiantVortex.CoreWKBPhysicalIdentity
public import GiantVortex.CoreWKBRemainderCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite-window analytic assembly. Actual radial estimates supplying
these explicit hypotheses are proved separately. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem finite_window_remainder {L M R K b β A B : ℝ} {p Φ d g ed : ℝ → ℝ}
    (hL : 1 ≤ L) (hLM : L < M) (hMR : 2 * M ≤ R) (hK : 1 ≤ K) (hb : 0 < b) (hA : A ≠ 0)
    (hρ : M ^ 3 / R ≤ 1 / L ^ 2) (hsmall : 2 * K ^ 2 / L ^ 2 ≤ 1)
    (hpc : ContDiffOn ℝ 1 p (Icc L M))
    (hp : ∀ x ∈ Icc L M, 0 < p x ∧ x ≤ K * p x)
    (hv : ∀ x ∈ Icc L M, |p x - b * x| ≤ K * (1 / x + x ^ 2 / R))
    (hdp : ∀ x ∈ Icc L M, |derivWithin p (Icc L M) x| ≤ K)
    (he : ∀ x ∈ Icc L M, |p x - (b * x - β / (2 * b * x))| ≤
      K * (1 / x ^ 3 + x ^ 2 / R))
    (hd0 : ∀ x ∈ Icc L M, d x ≠ 0)
    (hrep : ∀ x ∈ Icc L M, Real.sqrt (R - x) * Φ x = A * d x + B * g x)
    (hdec : ∀ x ∈ Icc L M,
      d x = (Real.sqrt (p x))⁻¹ * Real.exp (-FiniteWeber.action p L x) * (1 + ed x))
    (hed : ContDiffOn ℝ 1 ed (Icc L M))
    (hedjet : ∀ x ∈ Icc L M, |ed x| + |derivWithin ed (Icc L M) x| / p x ≤ K / L ^ 2)
    (hqc : ContDiffOn ℝ 1 (fun x => (B / A) * (g x / d x)) (Icc L M))
    (hqjet : ∀ x ∈ Icc L M,
      |(B / A) * (g x / d x)| +
        |derivWithin (fun t => (B / A) * (g t / d t)) (Icc L M) x| / p x ≤ 1 / L ^ 2) :
    let H : ℝ → ℝ := fun x =>
      (Real.sqrt R)⁻¹ * A * (Real.sqrt b)⁻¹ * Real.exp (b * L ^ 2 / 2) *
        L ^ (-β / (2 * b)) * x ^ ((β / b - 1) / 2) * Real.exp (-b * x ^ 2 / 2)
    let r : ℝ → ℝ := fun x => Φ x / H x - 1
    ContDiffOn ℝ 1 r (Icc L M) ∧
      (∀ x ∈ Icc L M, Φ x = H x * (1 + r x)) ∧
      ∀ x ∈ Icc L M, |r x| + |derivWithin r (Icc L M) x| / p x ≤
        (81 * (3 + 10 * K + 8 * K ^ 2 + (3 / 2 : ℝ) * (K + K ^ 3))) / L ^ 2 := by
  have hL0 := zero_lt_one.trans_le hL
  have hK0 := zero_le_one.trans hK
  have hR : 0 < R := by linarith only [hL, hLM, hMR]
  have hpos : ∀ x ∈ Icc L M, 0 < p x := fun x hx => (hp x hx).1
  have hKL : K / L ^ 2 ≤ 1 := by
    apply le_trans _ hsmall
    apply div_le_div_of_nonneg_right _ (sq_nonneg L)
    nlinarith only [hK, mul_nonneg (sub_nonneg.mpr hK) hK0]
  have hunit : 1 / L ^ 2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hL0)).2
    nlinarith only [hL, sq_nonneg (L - 1)]
  have h₁ := radius_factor_window hL hLM hMR hK0 hρ hp
  have h₂ := symbol_factor_window hL hLM hR hK0 hb hρ hsmall hpc hp hv hdp
  have h₃ := action_factor_window hL hLM hR hK hb hρ hsmall hpc hp he
  have h₄ := one_add_correction hpos hed hKL hedjet
  have h₅ := one_add_correction hpos hqc hunit hqjet
  let F : ℝ → ℝ := fun x =>
    Real.sqrt (R / (R - x)) * Real.sqrt (b * x / p x) *
      Real.exp (-(FiniteWeber.action p L x -
        (b / 2 * (x ^ 2 - L ^ 2) - β / (2 * b) * (Real.log x - Real.log L)))) *
      (1 + ed x) * (1 + (B / A) * (g x / d x)) - 1
  have hF := five_factor_correction hpos h₁.1 h₂.1 h₃.1 h₄.1 h₅.1
    h₁.2.1 h₂.2.1 h₃.2.1 h₄.2.1 h₅.2.1 h₁.2.2 h₂.2.2 h₃.2.2 h₄.2.2 h₅.2.2
  let H : ℝ → ℝ := fun x =>
    (Real.sqrt R)⁻¹ * A * (Real.sqrt b)⁻¹ * Real.exp (b * L ^ 2 / 2) *
      L ^ (-β / (2 * b)) * x ^ ((β / b - 1) / 2) * Real.exp (-b * x ^ 2 / 2)
  have hH : ∀ x ∈ Icc L M, H x ≠ 0 := by
    intro x hx
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hR).ne') hA)
        (inv_ne_zero (Real.sqrt_pos.mpr hb).ne')) (Real.exp_ne_zero _))
      (Real.rpow_pos_of_pos hL0 _).ne')
      (Real.rpow_pos_of_pos (hL0.trans_le hx.1) _).ne') (Real.exp_ne_zero _)
  have hphysical : ∀ x ∈ Icc L M, Φ x = H x * (1 + F x) := by
    intro x hx
    have hi := physical_five_factor_identity (β := β) hR hb hL0 (hL0.trans_le hx.1)
      (show x < R by linarith only [hx.2, hMR, hL, hLM]) (hp x hx).1 hA
      (hd0 x hx) (hrep x hx) (hdec x hx)
    dsimp only at hi
    rw [hi]
    dsimp only [H, F]
    ring
  apply quotient_correction_of_factorization hH hF.1 hphysical
  intro x hx
  convert hF.2 x hx using 1
  ring

end GiantVortex.CoreWKB
end
