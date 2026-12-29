module

public import GiantVortex.WeberActualModelKernel
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Positive linear coordinate scaling of both actual closed-ray scalar
jets. The value and velocity are transformed together; no differentiated
asymptotic estimate or ordinary derivative of an endpoint clamp is used. -/

public section

open Set

namespace GiantVortex.LeftlineClosedRayScalarJetScalingV1

open WeberActualModelKernel

theorem exists_scaled_scalar_jet {b c scale amp : ℝ}
    (hscale : 0 < scale) (hmap : scale * b ≤ c)
    (u v : C(Iic c, ℝ)) (V : ℝ → ℝ)
    (hu : ∀ x : Iic c, HasDerivWithinAt (clamp u) (v x) (Iic c) (x : ℝ))
    (hv : ∀ x : Iic c,
      HasDerivWithinAt (clamp v) (V x * u x) (Iic c) (x : ℝ)) :
    ∃ D E : C(Iic b, ℝ),
      (∀ y : Iic b,
        D y = amp * u ⟨scale * (y : ℝ),
          (mul_le_mul_of_nonneg_left y.property hscale.le).trans hmap⟩ ∧
        E y = amp * scale * v ⟨scale * (y : ℝ),
          (mul_le_mul_of_nonneg_left y.property hscale.le).trans hmap⟩) ∧
      (∀ y : Iic b,
        HasDerivWithinAt (clamp D) (E y) (Iic b) (y : ℝ) ∧
        HasDerivWithinAt (clamp E)
          ((scale ^ 2 * V (scale * (y : ℝ))) * D y) (Iic b) (y : ℝ)) := by
  have hm : MapsTo (fun t : ℝ => scale * t) (Iic b) (Iic c) := by
    intro t ht
    exact (mul_le_mul_of_nonneg_left ht hscale.le).trans hmap
  let flip : C(Iic b, Iic c) :=
    ⟨fun y => ⟨scale * (y : ℝ), hm y.property⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let D : C(Iic b, ℝ) :=
    ⟨fun y => amp * u (flip y), continuous_const.mul (u.continuous.comp flip.continuous)⟩
  let E : C(Iic b, ℝ) :=
    ⟨fun y => amp * scale * v (flip y),
      continuous_const.mul (v.continuous.comp flip.continuous)⟩
  have hDform (t : ℝ) (ht : t ∈ Iic b) :
      clamp D t = amp * clamp u (scale * t) := by
    rw [clamp_apply D ht, clamp_apply u (hm ht)]
    rfl
  have hEform (t : ℝ) (ht : t ∈ Iic b) :
      clamp E t = amp * scale * clamp v (scale * t) := by
    rw [clamp_apply E ht, clamp_apply v (hm ht)]
    rfl
  refine ⟨D, E, fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro y
  have hsa : HasDerivAt (fun t : ℝ => scale * t) scale (y : ℝ) := by
    with_unfolding_all simpa only [mul_one, id_eq] using ((hasDerivAt_id (y : ℝ)).const_mul scale)
  have hs : HasDerivWithinAt (fun t : ℝ => scale * t) scale (Iic b) (y : ℝ) :=
    hsa.hasDerivWithinAt
  constructor
  · have hd := ((hu (flip y)).comp (y : ℝ) hs hm).const_mul amp
    have heq : amp * (v (flip y) * scale) = E y := by
      change amp * (v (flip y) * scale) = amp * scale * v (flip y)
      ring
    exact (hd.congr_deriv heq).congr_of_mem hDform y.property
  · have hd := ((hv (flip y)).comp (y : ℝ) hs hm).const_mul (amp * scale)
    have heq : (amp * scale) * ((V (flip y) * u (flip y)) * scale) =
        (scale ^ 2 * V (scale * (y : ℝ))) * D y := by
      change (amp * scale) * ((V (scale * (y : ℝ)) * u (flip y)) * scale) =
        (scale ^ 2 * V (scale * (y : ℝ))) * (amp * u (flip y))
      ring
    exact (hd.congr_deriv heq).congr_of_mem hEform y.property

/-- A jointly continuous family stays jointly continuous when both its
positive coordinate scale and amplitude vary continuously. -/
theorem scaled_family_joint_continuous {A : Type*} [TopologicalSpace A] {b c : ℝ}
    (u : A → C(Iic c, ℝ))
    (hu : Continuous (fun p : A × Iic c => u p.1 p.2))
    (scale amp : A → ℝ) (hs : Continuous scale) (ha : Continuous amp)
    (hpos : ∀ a, 0 < scale a) (hmap : ∀ a, scale a * b ≤ c) :
    Continuous (fun p : A × Iic b => amp p.1 * u p.1
      ⟨scale p.1 * (p.2 : ℝ),
        (mul_le_mul_of_nonneg_left p.2.property (hpos p.1).le).trans (hmap p.1)⟩) := by
  have hm : Continuous (fun p : A × Iic b =>
      (⟨scale p.1 * (p.2 : ℝ),
        (mul_le_mul_of_nonneg_left p.2.property (hpos p.1).le).trans (hmap p.1)⟩ : Iic c)) :=
    ((hs.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact (ha.comp continuous_fst).mul (hu.comp (continuous_fst.prodMk hm))

end GiantVortex.LeftlineClosedRayScalarJetScalingV1

end
