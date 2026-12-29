module

public import GiantVortex.CoefficientNormalizationLimit
public import GiantVortex.CompactDegreeUniformity
public import GiantVortex.UniformDegreeErrorLimit

/-! Uniform coefficient normalization at fixed matching distance. This generic
arithmetic step consumes separately proved amplitude and slope convergence. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.CoefficientNormalization

theorem exists_uniform_normalization_cutoff
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) {N : ℕ} {L : ℝ} (hL : 0 < L)
    (A b : J → Ici N → ℝ) (A₀ Ctail : J → ℝ)
    (hA₀ : Continuous A₀) (hCtail : Continuous Ctail) (hC : ∀ β, Ctail β ≠ 0)
    (hA : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (β : J) (n : Ici N), M ≤ (n : ℕ) → |A β n - A₀ β| < ε)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (β : J) (n : Ici N), M ≤ (n : ℕ) → |b β n - sqrt (β.1 : ℝ)| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (β : J) (n : Ici N), M ≤ (n : ℕ) →
      |A β n * (sqrt (b β n))⁻¹ * exp (b β n * L ^ 2 / 2) *
          L ^ (-(β.1 : ℝ) / (2 * b β n)) / Ctail β -
        A₀ β * (sqrt (sqrt (β.1 : ℝ)))⁻¹ * exp (sqrt (β.1 : ℝ) * L ^ 2 / 2) *
          L ^ (-(β.1 : ℝ) / (2 * sqrt (β.1 : ℝ))) / Ctail β| < ε := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  apply CompactDegreeUniformity.exists_uniform_cutoff
  intro xs x hxs ns hns
  have hβ : Continuous (fun β : J => (β.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hAs := CompactDegreeUniformity.tendsto_of_uniform_degree_error
    A A₀ hA₀ hA xs x hxs ns hns
  have hbs := CompactDegreeUniformity.tendsto_of_uniform_degree_error
    b (fun β => sqrt (β.1 : ℝ)) (continuous_sqrt.comp hβ) hb xs x hxs ns hns
  have hfinite := tendsto_normalized_coefficient hAs hbs ((hβ.tendsto x).comp hxs)
    ((hCtail.tendsto x).comp hxs) (sqrt_pos.mpr x.1.property.1) (hC x) hL
  have hlim := tendsto_normalized_coefficient ((hA₀.tendsto x).comp hxs)
    (((continuous_sqrt.comp hβ).tendsto x).comp hxs) ((hβ.tendsto x).comp hxs)
    ((hCtail.tendsto x).comp hxs) (sqrt_pos.mpr x.1.property.1) (hC x) hL
  simpa only [Function.comp_def, sub_self, abs_zero] using
    (continuous_abs.tendsto _).comp (hfinite.sub hlim)

end GiantVortex.CoefficientNormalization
end
