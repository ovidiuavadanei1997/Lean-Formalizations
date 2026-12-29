module

public import GiantVortex.ContinuousIntervalMixedInverse
public import GiantVortex.ScalarReductionOfOrder

/-! Full forced-equation and uniqueness characterization for any map having the
literal mixed response. This transfers the existing construction to the same
inverse used by a weighted estimate. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedInverseCharacterization
open IntervalC1 ScalarReductionOfOrder ScalarMixedGreenCalculus

theorem of_literal_frame {K T : ℝ} (hKT : K < T) {V d dp ell ellp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x*d x) (Icc K T) x)
    (hell : ∀ x ∈ Icc K T, HasDerivWithinAt ell (ellp x) (Icc K T) x)
    (hellp : ∀ x ∈ Icc K T, HasDerivWithinAt ellp (V x*ell x) (Icc K T) x)
    (hne : ∀ x ∈ Icc K T, d x ≠ 0) (hellK : ell K = 0)
    (hW : ∀ x ∈ Icc K T, ell x*dp x-ellp x*d x = -1)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d ell (IccExtend hKT.le F) K T x) :
    ∀ F : C(Icc K T, ℝ),
      (∀ x : Icc K T, velocity (S F) x =
        responseJet d dp ell ellp (IccExtend hKT.le F) K T x) ∧
      (∀ x : Icc K T, value (S F) x = ∫ s in K..T,
        (if (x : ℝ) ≤ s then -ell x*d s else -d x*ell s)*IccExtend hKT.le F s) ∧
      (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (S F) x) ∧
        ∀ x : Icc K T, HasDerivWithinAt g
          (V x*value (S F) x+F x) (Icc K T) (x : ℝ)) ∧
      value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
      (value (S F) ⟨T, hKT.le, le_rfl⟩*dp T-
        velocity (S F) ⟨T, hKT.le, le_rfl⟩*d T = 0) ∧
      (∀ z : Jet K T,
        (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity z x) ∧
          ∀ x : Icc K T, HasDerivWithinAt g (V x*value z x+F x) (Icc K T) (x : ℝ)) →
        value z ⟨K, le_rfl, hKT.le⟩ = 0 →
        (value z ⟨T, hKT.le, le_rfl⟩*dp T-velocity z ⟨T, hKT.le, le_rfl⟩*d T = 0) →
        z = S F) :=
  have hdc : ContinuousOn d (Icc K T) := fun x hx => (hd x hx).continuousWithinAt
  have hdpc : ContinuousOn dp (Icc K T) := fun x hx => (hdp x hx).continuousWithinAt
  have hellc : ContinuousOn ell (Icc K T) := fun x hx => (hell x hx).continuousWithinAt
  have hellpc : ContinuousOn ellp (Icc K T) := fun x hx => (hellp x hx).continuousWithinAt
  (ContinuousIntervalMixedInverse.exists_mixedInverse hKT hdc hdpc hellc hellpc
    hd hdp hell hellp hne hellK hW).elim (fun S0 hS0 =>
      have heq : S = S0 := LinearMap.ext (fun F => ext_value hKT (fun x =>
        (hS F x).trans ((hS0.2 F).1 x).symm))
      fun F => heq ▸ ⟨(hS0.2 F).2.1, (hS0.2 F).2.2.1, (hS0.2 F).2.2.2.1,
        (hS0.2 F).2.2.2.2.1, (hS0.2 F).2.2.2.2.2.1, (hS0.2 F).2.2.2.2.2.2.2⟩)

theorem of_literal_formula {K T : ℝ} (hKT : K < T) {V d dp : ℝ → ℝ}
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x*d x) (Icc K T) x)
    (hpos : ∀ x ∈ Icc K T, 0 < d x)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hS : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      value (S F) x = response d (companion d K) (IccExtend hKT.le F) K T x) :
    ∀ F : C(Icc K T, ℝ),
      (∀ x : Icc K T, velocity (S F) x = responseJet d dp (companion d K)
        (companionJet d dp K) (IccExtend hKT.le F) K T x) ∧
      (∀ x : Icc K T, value (S F) x = ∫ s in K..T,
        (if (x : ℝ) ≤ s then -(companion d K x)*d s else -d x*companion d K s)*
          IccExtend hKT.le F s) ∧
      (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (S F) x) ∧
        ∀ x : Icc K T, HasDerivWithinAt g
          (V x*value (S F) x+F x) (Icc K T) (x : ℝ)) ∧
      value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
      (value (S F) ⟨T, hKT.le, le_rfl⟩*dp T-
        velocity (S F) ⟨T, hKT.le, le_rfl⟩*d T = 0) ∧
      (∀ z : Jet K T,
        (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity z x) ∧
          ∀ x : Icc K T, HasDerivWithinAt g (V x*value z x+F x) (Icc K T) (x : ℝ)) →
        value z ⟨K, le_rfl, hKT.le⟩ = 0 →
        (value z ⟨T, hKT.le, le_rfl⟩*dp T-velocity z ⟨T, hKT.le, le_rfl⟩*d T = 0) →
        z = S F) :=
  have hne : ∀ x ∈ Icc K T, d x ≠ 0 := fun x hx => (hpos x hx).ne'
  of_literal_frame hKT hd hdp (fun _x hx => hasDerivWithinAt_companion hd hne hx)
    (fun _x hx => hasDerivWithinAt_companionJet hd hdp hne hx) hne
    (companion_left d K) (fun x hx => companion_wronskian d dp K (hne x hx)) S hS

end GiantVortex.ScalarMixedInverseCharacterization
end
