module

public import GiantVortex.TerminalWKBParameterKernel
public import GiantVortex.FiniteWeberVolterraKernel
public import Mathlib.Topology.UniformSpace.Compact

/-! Joint continuity and uniform fixed-window parameter control of the
literal weighted terminal kernel, from actual coefficient continuity. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.FiniteWeberVolterra

theorem kernel_family_joint_continuous {A : Type*} [TopologicalSpace A]
    (p E : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hE : Continuous (fun z : A × ℝ => E z.1 z.2)) (hp0 : ∀ a x, p a x ≠ 0) (L : ℝ) :
    Continuous (fun z : A × (ℝ × ℝ) => terminalKernel (p z.1) L z.2.1 z.2.2 * E z.1 z.2.2) := by
  exact
    let hS := TerminalWKB.action_joint_continuous p hp L
    let hx := hS.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    let hs := hS.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    let hps := hp.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    ((continuous_const.sub (continuous_exp.comp (continuous_const.mul (hs.sub hx)))).div
      (continuous_const.mul hps) (fun z => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 z.1 z.2.2))).mul
        (hE.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem eventually_kernel_difference_lt {A : Type*} [TopologicalSpace A]
    (p E : A → ℝ → ℝ) (hp : Continuous (fun z : A × ℝ => p z.1 z.2))
    (hE : Continuous (fun z : A × ℝ => E z.1 z.2)) (hp0 : ∀ a x, p a x ≠ 0)
    (L M : ℝ) (a₀ : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ x ∈ Icc L M, ∀ s ∈ Icc L M,
      |terminalKernel (p a) L x s * E a s - terminalKernel (p a₀) L x s * E a₀ s| < ε := by
  let K := fun a : A => fun z : ℝ × ℝ => terminalKernel (p a) L z.1 z.2 * E a z.2
  obtain ⟨v, hv, hsmall⟩ := (isCompact_Icc.prod isCompact_Icc).mem_uniformity_of_prod
    (s := (univ : Set A)) (k := (Icc L M) ×ˢ (Icc L M)) (f := K)
    (kernel_family_joint_continuous p E hp hE hp0 L).continuousOn (mem_univ a₀)
    (Metric.dist_mem_uniformity hε)
  have hv' : v ∈ 𝓝 a₀ := by simpa only [nhdsWithin_univ] using hv
  filter_upwards [hv'] with a ha x hx s hs
  have h := hsmall a ha (x, s) ⟨hx, hs⟩
  change dist (K a (x, s)) (K a₀ (x, s)) < ε at h
  simpa only [Real.dist_eq, K] using h

end GiantVortex.FiniteWeberVolterra
end
