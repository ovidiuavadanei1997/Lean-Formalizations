module

public import GiantVortex.LeftlineRawScalarRecoveryV1
public import GiantVortex.WeberActualModelKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual inhomogeneous scalar response, after both literal improper
integrals have genuine absolute L1. All first jets and zero normalization
are produced from the actual cumulative FTC, never from a norm estimate. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.LeftlineForcedScalarResponseV1

open WeberActualModelKernel LeftlineRawScalarRecoveryV1

/-- The literal nested source S(f), together with its actual velocity and
inhomogeneous ODE. The two L1 inputs have the separate Gaussian producer. -/
theorem exists_forced_scalar_response {c : ℝ}
    (D E V f : C(Iic c, ℝ))
    (hD : ∀ x : Iic c, HasDerivWithinAt (clamp D) (E x) (Iic c) (x : ℝ))
    (hE : ∀ x : Iic c, HasDerivWithinAt (clamp E) (V x * D x) (Iic c) (x : ℝ))
    (hpos : ∀ x, 0 < D x)
    (hDf : IntegrableOn (fun t : ℝ => clamp D t * clamp f t) (Iic c))
    (hOuter : IntegrableOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ *
      ∫ t : ℝ in Iic s, clamp D t * clamp f t) (Iic c)) :
    ∃ S Sp : C(Iic c, ℝ),
      (∀ x : Iic c,
        S x = D x * (∫ s : ℝ in Iic (x : ℝ), (clamp D s ^ 2)⁻¹ *
          ∫ t : ℝ in Iic s, clamp D t * clamp f t) ∧
        Sp x = E x * (∫ s : ℝ in Iic (x : ℝ), (clamp D s ^ 2)⁻¹ *
          ∫ t : ℝ in Iic s, clamp D t * clamp f t) +
            (∫ t : ℝ in Iic (x : ℝ), clamp D t * clamp f t) / D x) ∧
      (∀ x : Iic c,
        HasDerivWithinAt (clamp S) (Sp x) (Iic c) (x : ℝ) ∧
        HasDerivWithinAt (clamp Sp) (V x * S x + f x) (Iic c) (x : ℝ)) ∧
      Tendsto (fun x : Iic c => S x / D x)
        (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 (0 : ℝ)) := by
  let Hraw : ℝ → ℝ := fun s => ∫ t : ℝ in Iic s, clamp D t * clamp f t
  have hh := cumulative_actual_jet_and_zero_limit hDf
    (((clamp_continuous D).mul (clamp_continuous f)).continuousOn)
  have hcH : ContinuousOn Hraw (Iic c) := fun x hx => (hh.1 x hx).continuousWithinAt
  let H : C(Iic c, ℝ) :=
    ⟨fun x => Hraw x, continuousOn_iff_continuous_domRestrict.mp hcH⟩
  have hout : ContinuousOn (fun s : ℝ => (clamp D s ^ 2)⁻¹ * Hraw s) (Iic c) :=
    ((inverseSquare_continuous D hpos).continuousOn).mul hcH
  have hj := cumulative_actual_jet_and_zero_limit hOuter hout
  let Jraw : ℝ → ℝ := fun x => ∫ s : ℝ in Iic x, (clamp D s ^ 2)⁻¹ * Hraw s
  have hcJ : ContinuousOn Jraw (Iic c) := fun x hx => (hj.1 x hx).continuousWithinAt
  let J : C(Iic c, ℝ) :=
    ⟨fun x => Jraw x, continuousOn_iff_continuous_domRestrict.mp hcJ⟩
  have hH (x : Iic c) : HasDerivWithinAt (clamp H) (D x * f x) (Iic c) (x : ℝ) := by
    have hd := hh.1 x x.property
    rw [clamp_apply D x.property, clamp_apply f x.property] at hd
    apply hd.congr_of_mem ?_ x.property
    intro y hy
    rw [clamp_apply H hy]
    rfl
  have hJ (x : Iic c) : HasDerivWithinAt (clamp J)
      ((D x ^ 2)⁻¹ * H x) (Iic c) (x : ℝ) := by
    have hd := hj.1 x x.property
    rw [clamp_apply D x.property] at hd
    apply hd.congr_of_mem ?_ x.property
    intro y hy
    rw [clamp_apply J hy]
    rfl
  have hne : ∀ x, D x ≠ 0 := fun x => (hpos x).ne'
  let S : C(Iic c, ℝ) := ⟨fun x => D x * J x, D.continuous.mul J.continuous⟩
  let Sp : C(Iic c, ℝ) := ⟨fun x => E x * J x + H x / D x,
    (E.continuous.mul J.continuous).add (H.continuous.div D.continuous hne)⟩
  have happ (F : C(Iic c, ℝ)) (x : Iic c) : clamp F (x : ℝ) = F x :=
    clamp_apply F x.property
  refine ⟨S, Sp, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro x
    constructor
    · change HasDerivWithinAt (fun t => clamp D t * clamp J t)
        (E x * J x + H x / D x) (Iic c) (x : ℝ)
      convert (hD x).mul (hJ x) using 1
      simp only [happ]
      field_simp [hne x]
    · change HasDerivWithinAt
        (fun t => clamp E t * clamp J t + clamp H t / clamp D t)
        (V x * (D x * J x) + f x) (Iic c) (x : ℝ)
      convert ((hE x).mul (hJ x)).add ((hH x).div (hD x)
        (by rw [happ]; exact hne x)) using 1
      simp only [happ]
      field_simp [hne x]
      ring
  · have ht : Tendsto (fun x : Iic c => Jraw x)
        (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 (0 : ℝ)) := hj.2.comp tendsto_comap
    apply ht.congr
    intro x
    change J x = (D x * J x) / D x
    exact (mul_div_cancel_left₀ (J x) (hne x)).symm

end GiantVortex.LeftlineForcedScalarResponseV1

end
