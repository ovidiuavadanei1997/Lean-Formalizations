module

public import GiantVortex.CoreWKBErrorNumeric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Combining genuine C¹ correction factors with their weighted jets. -/

public section
open Set
namespace GiantVortex.CoreWKB

theorem product_correction_bounds {I : Set ℝ} {p f g : ℝ → ℝ} {K a b : ℝ}
    (hK : 1 ≤ K) (hp : ∀ x ∈ I, 0 < p x)
    (hf : ContDiffOn ℝ 1 f I) (hg : ContDiffOn ℝ 1 g I)
    (hfval : ∀ x ∈ I, |f x| ≤ K) (hgval : ∀ x ∈ I, |g x| ≤ 3)
    (hferr : ∀ x ∈ I, |f x - 1| + |derivWithin f I x| / p x ≤ a)
    (hgerr : ∀ x ∈ I, |g x - 1| + |derivWithin g I x| / p x ≤ b) :
    ContDiffOn ℝ 1 (fun x => f x * g x) I ∧
      (∀ x ∈ I, |f x * g x| ≤ 3 * K) ∧
      ∀ x ∈ I,
        |f x * g x - 1| + |derivWithin (fun t => f t * g t) I x| / p x ≤ 3 * a + K * b := by
  refine ⟨hf.mul hg, ?_, ?_⟩
  · intro x hx
    rw [abs_mul]
    calc
      |f x| * |g x| ≤ K * 3 := mul_le_mul (hfval x hx) (hgval x hx)
        (abs_nonneg _) ((abs_nonneg _).trans (hfval x hx))
      _ = _ := mul_comm _ _
  · intro x hx
    rw [derivWithin_fun_mul (hf.differentiableOn (by norm_num) x hx)
      (hg.differentiableOn (by norm_num) x hx)]
    exact product_jet_bound (hp x hx) hK (hfval x hx) (hgval x hx) (hferr x hx) (hgerr x hx)

/-- Five factors suffice for the physical-radius, symbol, action, Volterra,
and relative-growing corrections in the manuscript's reduction. -/
theorem five_factor_correction {I : Set ℝ} {p f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ}
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (hp : ∀ x ∈ I, 0 < p x)
    (h₁ : ContDiffOn ℝ 1 f₁ I) (h₂ : ContDiffOn ℝ 1 f₂ I)
    (h₃ : ContDiffOn ℝ 1 f₃ I) (h₄ : ContDiffOn ℝ 1 f₄ I) (h₅ : ContDiffOn ℝ 1 f₅ I)
    (v₁ : ∀ x ∈ I, |f₁ x| ≤ 3) (v₂ : ∀ x ∈ I, |f₂ x| ≤ 3)
    (v₃ : ∀ x ∈ I, |f₃ x| ≤ 3) (v₄ : ∀ x ∈ I, |f₄ x| ≤ 3) (v₅ : ∀ x ∈ I, |f₅ x| ≤ 3)
    (e₁ : ∀ x ∈ I, |f₁ x - 1| + |derivWithin f₁ I x| / p x ≤ a₁)
    (e₂ : ∀ x ∈ I, |f₂ x - 1| + |derivWithin f₂ I x| / p x ≤ a₂)
    (e₃ : ∀ x ∈ I, |f₃ x - 1| + |derivWithin f₃ I x| / p x ≤ a₃)
    (e₄ : ∀ x ∈ I, |f₄ x - 1| + |derivWithin f₄ I x| / p x ≤ a₄)
    (e₅ : ∀ x ∈ I, |f₅ x - 1| + |derivWithin f₅ I x| / p x ≤ a₅) :
    let r : ℝ → ℝ := fun x => f₁ x * f₂ x * f₃ x * f₄ x * f₅ x - 1
    ContDiffOn ℝ 1 r I ∧
      ∀ x ∈ I, |r x| + |derivWithin r I x| / p x ≤
        81 * (a₁ + a₂ + a₃ + a₄ + a₅) := by
  obtain ⟨h12, v12, e12⟩ := product_correction_bounds (by norm_num : (1 : ℝ) ≤ 3)
    hp h₁ h₂ v₁ v₂ e₁ e₂
  obtain ⟨h123, v123, e123⟩ := product_correction_bounds (by norm_num : (1 : ℝ) ≤ 3 * 3)
    hp h12 h₃ v12 v₃ e12 e₃
  obtain ⟨h1234, v1234, e1234⟩ := product_correction_bounds (by norm_num : (1 : ℝ) ≤ 3 * (3 * 3))
    hp h123 h₄ v123 v₄ e123 e₄
  obtain ⟨h12345, _, e12345⟩ := product_correction_bounds (by norm_num : (1 : ℝ) ≤ 3 * (3 * (3 * 3)))
    hp h1234 h₅ v1234 v₅ e1234 e₅
  refine ⟨h12345.sub contDiffOn_const, ?_⟩
  intro x hx
  dsimp only
  rw [derivWithin_sub_const]
  convert e12345 x hx using 1
  ring

end GiantVortex.CoreWKB
end
