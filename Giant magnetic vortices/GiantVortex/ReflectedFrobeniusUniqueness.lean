module

public import GiantVortex.RadialFrobeniusNormalization
public import GiantVortex.ReflectedNormalizedJets
public import GiantVortex.SubtypeEndpointLimits
import Mathlib.Tactic.Linarith

/-! Unrestricted uniqueness survives the intrinsic physical-interval realization. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

theorem reflected_competitor_eq (n : ℕ) (hn : 1 ≤ n) (a b : ℝ)
    {K R c : ℝ} (hKR : K < R) (D E : C(Ico K R, ℝ)) (F G : ℝ → ℝ)
    (hrep : ∀ x : Ico K R, F x = D x ∧ G x = E x)
    (hjets : ∀ x : Ico K R,
      HasDerivWithinAt F (E x) (Ico K R) (x : ℝ) ∧
      HasDerivWithinAt G
        ((((n : ℝ) ^ 2 - 1 / 4) / (R - x) ^ 2 + 4 * a + 4 * b * (R - x) ^ 2) * D x)
        (Ico K R) (x : ℝ))
    (hvalue : Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
      (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 c))
    (hnorm : D ⟨K, le_rfl, hKR⟩ = 1) :
    ∀ x : Ico K R, D x = branch n a b (R - x) / branch n a b (R - K) := by
  let f := fun u : ℝ => F (R - u)
  let fp := fun u : ℝ => -G (R - u)
  have hf : ∀ u ∈ Ioc 0 (R - K), HasDerivWithinAt f (fp u) (Ioc 0 (R - K)) u := by
    intro u hu
    have h := (hjets ⟨R - u, ReflectedIntervalJets.radial_mem hu⟩).1
    rw [← (hrep ⟨R - u, ReflectedIntervalJets.radial_mem hu⟩).2] at h
    exact ReflectedIntervalJets.hasDerivWithinAt_reflect h
  have hfp : ∀ u ∈ Ioc 0 (R - K), HasDerivWithinAt fp
      ((((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2) * f u)
      (Ioc 0 (R - K)) u := by
    intro u hu
    have h := (hjets ⟨R - u, ReflectedIntervalJets.radial_mem hu⟩).2
    rw [← (hrep ⟨R - u, ReflectedIntervalJets.radial_mem hu⟩).1] at h
    simpa only [sub_sub_cancel, neg_neg, Pi.neg_def, f, fp] using
      (ReflectedIntervalJets.hasDerivWithinAt_reflect h).neg
  have ht : Tendsto (fun x : ℝ => F x / (R - x) ^ ((n : ℝ) + 1 / 2))
      (𝓝[<] R) (𝓝 c) := by
    apply SubtypeEndpointLimits.tendsto_representative (Ico_mem_nhdsLT hKR) _ _ _ hvalue
    intro x
    rw [(hrep x).1]
  have hv : Tendsto (fun u : ℝ => f u / u ^ ((n : ℝ) + 1 / 2))
      (𝓝[>] 0) (𝓝 c) := by
    simpa only [Function.comp_def, sub_sub_cancel, f] using
      ht.comp (SubtypeEndpointLimits.reflected_endpoint_tendsto R)
  have hunit : f (R - K) = 1 := by
    simp only [f, sub_sub_cancel]
    exact (hrep ⟨K, le_rfl, hKR⟩).1.trans hnorm
  intro x
  have h := normalized_branch_classification n hn a b (sub_pos.mpr hKR) f fp hf hfp hv
    hunit (R - x) (ReflectedIntervalJets.tail_mem x.property)
  simpa only [f, sub_sub_cancel, (hrep x).1] using h.1

end GiantVortex.RadialFrobenius
end
