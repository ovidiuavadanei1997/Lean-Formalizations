module

public import GiantVortex.Frozen.ModifiedBesselIV1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Interval.Set.OrdConnected
import GiantVortex.SaturatingBesselParameters
import GiantVortex.SaturatingBesselModeJets
import GiantVortex.SaturatingGreenResponse
import GiantVortex.ExteriorBesselLinearModes
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith

/-! The two physical pairs use one large-argument threshold. The closed-ray
responses have genuine derivatives at the cutoff, where the source has
only one-sided continuity. -/

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.Internal
open RadialExterior

private theorem mode_regular {R q y : ℝ} (hq : 0 < q) (hu : 0 < R + y) (ν : Fin 2) :
    let a := Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R)
    let b := fun t : ℝ => a * ∫ s in Ioi (0 : ℝ),
      Real.cosh s ^ ν.val * Real.exp (-(q * (R + t)) * Real.cosh s)
    let d := fun t => b t - Real.exp (-q * t)
    DifferentiableAt ℝ d y ∧ DifferentiableAt ℝ (deriv d) y := by
  intro a b d
  have hb (t : ℝ) (ht : 0 < R + t) : DifferentiableAt ℝ b t :=
    (ModifiedBessel.hasDerivAt_scaled_translated_moment hq ht a ν.val).differentiableAt
  have he (t : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-q * z)) (-q * Real.exp (-q * t)) t := by
    simpa only [mul_one, mul_comm (-q) (Real.exp _)] using ((hasDerivAt_id' t).const_mul (-q)).exp
  refine ⟨((hb y hu).hasDerivAt.fun_sub (he y)).differentiableAt, ?_⟩
  have hd : deriv d =ᶠ[𝓝 y] fun t => deriv b t - -q * Real.exp (-q * t) := by
    filter_upwards [Ioi_mem_nhds (show -R < y by linarith only [hu])] with t ht
    exact ((hb t (by linarith only [show -R < t from ht])).hasDerivAt.fun_sub (he t)).deriv
  have h₂ := ModifiedBessel.renormalized_mode_second_ode ⟨q, hq⟩ R y hu ν
  exact ((h₂.fun_sub ((he y).const_mul (-q))).congr_of_eventuallyEq hd).differentiableAt

private theorem response_regular {K y : ℝ} {w v w1 v1 : ℝ → ℝ} {a b : ℝ} (hy : y ∈ Ici K)
    (hw : ∀ t ∈ Ici K, HasDerivWithinAt w (w1 t) (Ici K) t)
    (hv : ∀ t ∈ Ici K, HasDerivWithinAt v (v1 t) (Ici K) t)
    (hw1 : HasDerivWithinAt w1 a (Ici K) y) (hv1 : HasDerivWithinAt v1 b (Ici K) y) :
    let d := fun t => w t - v t
    DifferentiableWithinAt ℝ d (Ici K) y ∧
      DifferentiableWithinAt ℝ (derivWithin d (Ici K)) (Ici K) y := by
  intro d
  refine ⟨((hw y hy).sub (hv y hy)).differentiableWithinAt, ?_⟩
  exact ((hw1.sub hv1).congr_of_mem (fun t ht =>
    ((hw t ht).sub (hv t ht)).derivWithin (uniqueDiffOn_Ici K t ht)) hy).differentiableWithinAt

/-- The saturating comparison with the same threshold for the mode and response. -/
theorem saturating_bessel_comparison_v1 :
∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J → ∀ K : ℝ, 1 ≤ K →
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ A : ℝ, 0 < A ∧
  (∀ R : ℝ, R₀ ≤ R →
    let ω : ℝ → ℝ := fun y => min ((1 + y - K) / (R + K)) 1
    ω K = 1 / (R + K) ∧
    ∀ β ∈ J, ∀ q : ℝ, ∀ ν : Fin 2,
      ((q = Real.sqrt 2 ∧ ν = 1) ∨ (q = Real.sqrt (2 * (β : ℝ)) ∧ ν = 0)) →
      let b : ℝ → ℝ := fun y => Real.sqrt (2 * q * R / Real.pi) * Real.exp (q * R) *
        ∫ t in Ioi (0 : ℝ), Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)
      let d : ℝ → ℝ := fun y => b y - Real.exp (-q * y)
      (∀ y ≥ K, DifferentiableAt ℝ d y ∧ DifferentiableAt ℝ (deriv d) y) ∧
      ∀ j : ℕ, j ≤ 2 →
        (∀ y ≥ K, Real.exp (q * y) * |iteratedDeriv j d y| ≤ A * ω y) ∧
        |iteratedDeriv j d K| ≤ A / R) ∧
  ∀ δ : ℝ, 0 < 4 * δ →
    4 * δ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ))))) →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, R₀ ≤ R → ∀ β ∈ J, ∀ q : ℝ, ∀ ν : Fin 2,
      ((q = Real.sqrt 2 ∧ ν = 1) ∨ (q = Real.sqrt (2 * (β : ℝ)) ∧ ν = 0)) →
      ∀ F : ℝ → ℝ, ContinuousOn F (Ici K) → ∀ M : ℝ, 0 < M →
      (∀ s ≥ K, |F s| ≤ M * Real.exp (-(q + 4 * δ) * s)) →
      let f : ℝ → ℝ := fun y => ∫ t in Ioi (0 : ℝ),
        Real.cosh t ^ ν.val * Real.exp (-(q * (R + y)) * Real.cosh t)
      let g : ℝ → ℝ := fun y => ModifiedBessel.I ν.val (q * (R + y))
      let G : ℝ → ℝ → ℝ := fun y s => (R + s) * (f y * g s - g y * f s)
      let P : ℝ → ℝ → ℝ := fun y s => Real.sinh (q * (s - y)) / q
      let d : ℝ → ℝ := fun y =>
        (∫ s in Ici y, G y s * F s) - ∫ s in Ici y, P y s * F s
      (∀ y ≥ K, IntegrableOn (fun s => G y s * F s) (Ici y) ∧
        IntegrableOn (fun s => P y s * F s) (Ici y)) ∧
      (∀ y ≥ K, DifferentiableWithinAt ℝ d (Ici K) y ∧
        DifferentiableWithinAt ℝ (derivWithin d (Ici K)) (Ici K) y) ∧
      ∀ j : ℕ, j ≤ 2 →
        (∀ y ≥ K, |iteratedDerivWithin j d (Ici K) y| ≤
          B * M * min ((1 + y - K) / (R + K)) 1 * Real.exp (-(q + 2 * δ) * y)) ∧
        |iteratedDerivWithin j d (Ici K) K| ≤ B * M / R :=
by
  intro J hJ _hinterval K hK
  obtain ⟨ρ, hρ, R₀, hR₀, hparams⟩ := exists_saturating_bessel_parameters J hJ.closure
  obtain ⟨A, hA, hmode⟩ := ModifiedBessel.exists_uniform_saturating_mode_jets K ρ hK hρ
  refine ⟨R₀, hR₀, A, hA, ?_, ?_⟩
  · intro R hlarge ω
    have hR := hR₀.trans hlarge
    refine ⟨(saturating_weight_at_cutoff hK hR).1, ?_⟩
    intro β hβ q ν hpair b d
    obtain ⟨hq, hq4, harg⟩ := hparams β hβ q (hpair.imp And.left And.left)
    have hp := hρ.trans_le hq
    have hm := hmode q hq hq4 R hR ((by norm_num : (2 : ℝ) ≤ 8).trans (harg R hlarge)) ν
    refine ⟨fun y hy => mode_regular hp (by linarith only [hR, hK, hy]) ν, ?_⟩
    intro j hj
    exact ⟨fun y hy => hm y hy j hj, saturating_mode_at_cutoff hK hR hA.le hp.le
      (hm K le_rfl j hj)⟩
  · intro δ hδ₄ _hgap
    have hδ : 0 < δ := by linarith only [hδ₄]
    obtain ⟨B, hB, hgreen⟩ := ForwardTailGreen.exists_uniform_saturating_green_jets ρ δ hρ hδ
    refine ⟨B, hB, ?_⟩
    intro R hlarge β hβ q ν hpair F hF M hM hFb f g G P d
    have hR := hR₀.trans hlarge
    obtain ⟨hq, hq4, harg⟩ := hparams β hβ q (hpair.imp And.left And.left)
    have hp := hρ.trans_le hq
    have hx := harg R hlarge
    have hg := hgreen K R q hK hR hq hq4 hx ν M hM.le F hF hFb
    refine ⟨fun y hy => ⟨(hg y hy).1, (hg y hy).2.1⟩, ?_, ?_⟩
    · intro y hy
      have hw := ForwardTailGreen.radial_response_jets ν hp hK hR
        ((by norm_num : (1 : ℝ) ≤ 8).trans hx) hδ₄ hM.le hF hFb
      have hv := ForwardTailGreen.planar_response_jets hp hδ₄ hM.le hF hFb
      exact response_regular (K := K) (y := y) hy (fun t ht => (hw t ht).2.2.1)
        (fun t ht => (hv t ht).2.2.1) (hw y hy).2.2.2 (hv y hy).2.2.2
    · intro j hj
      have bound (y : ℝ) (hy : K ≤ y) :=
        saturating_green_rate hK hR hy hB.le hM.le hδ ((hg y hy).2.2 j hj)
      exact ⟨bound, saturating_green_at_cutoff hK hR hB.le hM.le hp.le hδ (bound K le_rfl)⟩

end GiantVortex.Internal
end
