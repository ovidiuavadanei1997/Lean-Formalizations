module

public import GiantVortex.FiniteWeberRepresentationJets

/-! Uniqueness on the physical interval for source-normalized finite frames. -/

public section
open Set
namespace GiantVortex.FiniteWeberBasis

/-- In a unit-Wronskian scalar frame, matching position and velocity at any
point determines a solution throughout the closed interval. -/
theorem eqOn_of_same_jets {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (V d g F H : ℝ → ℝ) (hV : ContinuousOn V (Icc a b))
    (hd : ContDiffOn ℝ 2 d (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hF : ContDiffOn ℝ 2 F (Icc a b)) (hH : ContDiffOn ℝ 2 H (Icc a b))
    (hdODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin d (Icc a b)) (Icc a b) t = V t * d t)
    (hgODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) t = V t * g t)
    (hFODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin F (Icc a b)) (Icc a b) t = V t * F t)
    (hHODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin H (Icc a b)) (Icc a b) t = V t * H t)
    (hW : d a * derivWithin g (Icc a b) a - derivWithin d (Icc a b) a * g a = 1)
    (hvalue : F x = H x)
    (hderiv : derivWithin F (Icc a b) x = derivWithin H (Icc a b) x) :
    EqOn F H (Icc a b) := by
  obtain ⟨A, hA, _⟩ := existsUnique_coefficients hab V d g F hV hd hg hF hdODE hgODE hFODE hW
  obtain ⟨B, hB, _⟩ := existsUnique_coefficients hab V d g H hV hd hg hH hdODE hgODE hHODE hW
  have hWx : d x * derivWithin g (Icc a b) x - derivWithin d (Icc a b) x * g x = 1 :=
    (wronskian_eq_on_Icc_of_contDiffOn hab V d g hd hg hdODE hgODE hx ⟨le_rfl, hab.le⟩).trans hW
  have hCA := representation_coefficients_at hab hd hg hF hA hx hWx
  have hCB := representation_coefficients_at hab hd hg hH hB hx hWx
  have hAB : A = B := Prod.ext
    (by simpa only [hvalue, hderiv, hCB.1] using hCA.1)
    (by simpa only [hvalue, hderiv, hCB.2] using hCA.2)
  exact hA.trans (by simpa only [hAB] using hB.symm)

/-- Terminal recessive data and initial growing Robin data with unit Wronskian
identify both members of the finite frame on the physical interval. -/
theorem eqOn_of_normalized_frames {a b : ℝ} (hab : a < b)
    (V d g u v : ℝ → ℝ) (hV : ContinuousOn V (Icc a b))
    (hd : ContDiffOn ℝ 2 d (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hu : ContDiffOn ℝ 2 u (Icc a b)) (hv : ContDiffOn ℝ 2 v (Icc a b))
    (hdODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin d (Icc a b)) (Icc a b) t = V t * d t)
    (hgODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) t = V t * g t)
    (huODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin u (Icc a b)) (Icc a b) t = V t * u t)
    (hvODE : ∀ t ∈ Icc a b,
      derivWithin (derivWithin v (Icc a b)) (Icc a b) t = V t * v t)
    (hW : d a * derivWithin g (Icc a b) a - derivWithin d (Icc a b) a * g a = 1)
    (hWuv : u a * derivWithin v (Icc a b) a - derivWithin u (Icc a b) a * v a = 1)
    (hvalue : u b = d b)
    (hderiv : derivWithin u (Icc a b) b = derivWithin d (Icc a b) b)
    {G Gp : ℝ} (hG : G ≠ 0)
    (hgR : derivWithin g (Icc a b) a * G = g a * Gp)
    (hvR : derivWithin v (Icc a b) a * G = v a * Gp) :
    EqOn u d (Icc a b) ∧ EqOn v g (Icc a b) := by
  have hud : EqOn u d (Icc a b) := eqOn_of_same_jets hab ⟨hab.le, le_rfl⟩
    V d g u d hV hd hg hu hd hdODE hgODE huODE hdODE hW hvalue hderiv
  have hudp : ∀ x ∈ Icc a b, derivWithin u (Icc a b) x = derivWithin d (Icc a b) x :=
    fun x hx => derivWithin_congr hud (hud hx)
  have hWv : d a * derivWithin v (Icc a b) a - derivWithin d (Icc a b) a * v a = 1 := by
    simpa only [hud ⟨le_rfl, hab.le⟩, hudp a ⟨le_rfl, hab.le⟩] using hWuv
  have hvg := same_jets_of_robin_and_wronskian hG hvR hgR hWv hW
  exact ⟨hud, eqOn_of_same_jets hab ⟨le_rfl, hab.le⟩ V d g v g hV hd hg hv hg
    hdODE hgODE hvODE hgODE hW hvg.1 hvg.2⟩

end GiantVortex.FiniteWeberBasis
end
