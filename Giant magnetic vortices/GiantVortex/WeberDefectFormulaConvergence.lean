module

public import GiantVortex.CompactUniformArithmetic
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! Convergence of the expanded, literal WKB defect from convergence of
the scalar profile and the symbol jets on one compact window. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.WeberSymbolConvergence

theorem defect {X ι : Type*} [TopologicalSpace X] {s : Set X} {l : Filter ι}
    {Φ P P₁ P₂ : ι → X → ℝ} {φ p p₁ p₂ : X → ℝ} {βn : ι → ℝ} {β : ℝ}
    (hs : IsCompact s) (hΦ : TendstoUniformlyOn Φ φ l s)
    (hP : TendstoUniformlyOn P p l s) (hP₁ : TendstoUniformlyOn P₁ p₁ l s)
    (hP₂ : TendstoUniformlyOn P₂ p₂ l s) (hβ : Tendsto βn l (𝓝 β))
    (hφ : ContinuousOn φ s) (hp : ContinuousOn p s)
    (hp₁ : ContinuousOn p₁ s) (hp₂ : ContinuousOn p₂ s) (hp0 : ∀ x ∈ s, p x ≠ 0) :
    TendstoUniformlyOn
      (fun j x => βn j * Φ j x ^ 2 - (3 / 4 : ℝ) * P₁ j x ^ 2 / P j x ^ 2 +
        (1 / 2 : ℝ) * P₂ j x / P j x)
      (fun x => β * φ x ^ 2 - (3 / 4 : ℝ) * p₁ x ^ 2 / p x ^ 2 +
        (1 / 2 : ℝ) * p₂ x / p x) l s := by
  have hscalar := CompactUniformArithmetic.mul hs
    hβ.tendstoUniformly_const.tendstoUniformlyOn (CompactUniformArithmetic.pow hs hΦ hφ 2)
    continuousOn_const (hφ.pow 2)
  have hratio₁ := CompactUniformArithmetic.div hs
    (CompactUniformArithmetic.pow hs hP₁ hp₁ 2) (CompactUniformArithmetic.pow hs hP hp 2)
    (hp₁.pow 2) (hp.pow 2) (fun x hx => pow_ne_zero 2 (hp0 x hx))
  have hscale₁ := CompactUniformArithmetic.comp_real (g := fun z : ℝ => (3 / 4 : ℝ) * z)
    hs hratio₁ ((hp₁.pow 2).div (hp.pow 2) (fun x hx => pow_ne_zero 2 (hp0 x hx)))
    (continuous_const.mul continuous_id)
  have hratio₂ := CompactUniformArithmetic.div hs hP₂ hP hp₂ hp hp0
  have hscale₂ := CompactUniformArithmetic.comp_real (g := fun z : ℝ => (1 / 2 : ℝ) * z)
    hs hratio₂ (hp₂.div hp hp0) (continuous_const.mul continuous_id)
  have he : TendstoUniformlyOn
      (fun j x => βn j * Φ j x ^ 2 - (3 / 4 : ℝ) * (P₁ j x ^ 2 / P j x ^ 2) +
        (1 / 2 : ℝ) * (P₂ j x / P j x))
      (fun x => β * φ x ^ 2 - (3 / 4 : ℝ) * (p₁ x ^ 2 / p x ^ 2) +
        (1 / 2 : ℝ) * (p₂ x / p x)) l s := (hscalar.sub hscale₁).add hscale₂
  simpa only [mul_div_assoc] using he

end GiantVortex.WeberSymbolConvergence
end
