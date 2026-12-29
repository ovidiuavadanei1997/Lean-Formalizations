module

public import GiantVortex.FiniteWeberRepresentationJets

/-! The literal Wronskian coefficients represent every true scalar solution. -/

public section
open Set
namespace GiantVortex.FiniteWeberBasis

/-- Existence of coordinates and the genuine left endpoint jets give the
source's explicit coefficient formulas without any choice of coefficients. -/
theorem representation_from_wronskians {a b : ℝ} (hab : a < b)
    (V d g F : ℝ → ℝ) (hV : ContinuousOn V (Icc a b))
    (hd : ContDiffOn ℝ 2 d (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hF : ContDiffOn ℝ 2 F (Icc a b))
    (hdODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin d (Icc a b)) (Icc a b) x = V x * d x)
    (hgODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) x = V x * g x)
    (hFODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin F (Icc a b)) (Icc a b) x = V x * F x)
    (hW : d a * derivWithin g (Icc a b) a - derivWithin d (Icc a b) a * g a = 1) :
    let A := F a * derivWithin g (Icc a b) a - derivWithin F (Icc a b) a * g a
    let B := d a * derivWithin F (Icc a b) a - derivWithin d (Icc a b) a * F a
    ∀ x ∈ Icc a b, F x = A * d x + B * g x := by
  obtain ⟨C, hC, _⟩ := existsUnique_coefficients hab V d g F hV hd hg hF hdODE hgODE hFODE hW
  have hcoeff := representation_coefficients_at hab hd hg hF hC ⟨le_rfl, hab.le⟩ hW
  dsimp only
  intro x hx
  simpa only [hcoeff.1, hcoeff.2] using hC hx

end GiantVortex.FiniteWeberBasis
end
