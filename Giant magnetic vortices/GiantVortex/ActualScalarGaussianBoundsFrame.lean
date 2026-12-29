module

public import GiantVortex.ReflectedFrobeniusUniqueness
public import GiantVortex.ReflectedNormalizedJetUniqueness
public import GiantVortex.EmptyCoreUniformGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Identification of represented regular states with the literal normalized branch. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ActualScalarGaussianBounds
open RadialFrobenius

/-- The physical radial potential is the reflected Frobenius potential. -/
theorem potential_eq (n : ℕ) (β : ℝ) {R x : ℝ} (hR : R ≠ 0) (hx : R - x ≠ 0) :
    ((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - β - 1 / (4 * (R - x) ^ 2) =
      ((n : ℝ) ^ 2 - 1 / 4) / (R - x) ^ 2 +
        4 * (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) +
        4 * ((n : ℝ) ^ 2 / (4 * R ^ 4)) * (R - x) ^ 2 := by
  field_simp
  ring

/-- Both jets of any normalized regular-origin representative are the literal branch maps. -/
theorem frame_eq_normalized (n : ℕ) (hn : 1 ≤ n) (β : ℝ) {K R a : ℝ}
    (hR : R ≠ 0) (hKR : K < R) (D E : C(Ico K R, ℝ)) (d dp : ℝ → ℝ)
    (hvalues : ∀ x : Ico K R, d x = D x ∧ dp x = E x)
    (hjets : ∀ x : Ico K R,
      HasDerivWithinAt d (E x) (Ico K R) (x : ℝ) ∧
      HasDerivWithinAt dp
        ((((n : ℝ) / (R - x) - n * (R - x) / R ^ 2) ^ 2 - β -
          1 / (4 * (R - x) ^ 2)) * D x) (Ico K R) (x : ℝ))
    (hlim : Tendsto (fun x : Ico K R => D x / (R - x) ^ ((n : ℝ) + 1 / 2))
      (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R)) (𝓝 a))
    (hDK : D ⟨K, le_rfl, hKR⟩ = 1) :
    let af := -((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4
    let bf := (n : ℝ) ^ 2 / (4 * R ^ 4)
    (∀ x : Ico K R, D x = normalizedValueMap n af bf K R x) ∧
      ∀ x : Ico K R, E x = normalizedJetMap n af bf K R x := by
  have hvalue : ∀ x : Ico K R, D x = normalizedValueMap n
      (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4)) K R x :=
    reflected_competitor_eq n hn _ _ hKR D E d dp hvalues
      (fun x => ⟨(hjets x).1, (hjets x).2.congr_deriv
        (congrArg (fun v => v * D x) (potential_eq n β hR (sub_pos.mpr x.property.2).ne'))⟩)
      hlim hDK
  exact ⟨hvalue, normalized_jet_of_value_eq n _ _ K R D E d
    (fun x => (hvalues x).1) (fun x => (hjets x).1) hvalue⟩

end GiantVortex.ActualScalarGaussianBounds
end
