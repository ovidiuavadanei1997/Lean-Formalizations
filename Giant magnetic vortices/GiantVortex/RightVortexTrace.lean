module

public import GiantVortex.RightControlCanonical
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Tactic.NormNum

/-! Identification of the endpoint derivatives of the physical vortex from
its values on the closed ray in Lemma 8.5. -/

public section
open Set GiantVortex.PairedHalfLineC2
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {n : ℕ}

private theorem endpoint_deriv {x d : ℝ} {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivWithinAt g d (Ici x) x)
    (he : ∀ t : Ici x, f t = g t) : d = deriv f x :=
  (uniqueDiffOn_Ici x x le_rfl).eq_deriv (Ici x)
    (hg.congr_of_mem (fun t ht => he ⟨t, ht⟩) le_rfl) hf.hasDerivAt.hasDerivWithinAt

/-- On the ray translated by the magnetic radius, field values determine the
Cauchy data, including the ordinary derivatives of the shifted minimizer. -/
theorem cauchyTrace_of_minimum {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 2 ≤ n) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    {v : ExteriorC2Space β K} :
    let R := radialMagneticRadius hn β.property.1 hU hmin
    let Φ := fun y : ℝ => U.1 (R + y)
    let Γ := fun y : ℝ => (n : ℝ) / (R + y) * U.2 (R + y)
    (∀ y : Ici (K : ℝ), fieldG v 0 y = Γ y ∧ fieldH v 0 y = 1 - Φ y) →
    cauchyTrace v = ![Φ K, Γ K, deriv Φ K, deriv Γ K] := by
  intro R Φ Γ hv
  obtain ⟨hφ, ha, _⟩ := RadialVariation.classical_equations_of_minimum
    ((by decide : 1 ≤ 2).trans hn) hU hmin
  have hpos : 0 < R + (K : ℝ) :=
    add_pos ((radialMagneticRadius_characterization hn β.property.1 hU hmin R).mpr rfl).1 K.property
  have hshift : DifferentiableAt ℝ (fun y : ℝ => R + y) (K : ℝ) :=
    differentiableAt_id.const_add R
  have hΦ : DifferentiableAt ℝ Φ (K : ℝ) :=
    ((hφ.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hpos)).comp _ hshift
  have hΓ : DifferentiableAt ℝ Γ (K : ℝ) :=
    ((differentiableAt_const (n : ℝ)).fun_div hshift hpos.ne').fun_mul
      (((ha.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hpos)).comp _ hshift)
  let x : Ici (K : ℝ) := ⟨K, le_rfl⟩
  have hDΓ : fieldG v 1 x = deriv Γ K :=
    endpoint_deriv hΓ (hasDerivWithinAt_fieldG v 0 x) fun t =>
      (hv t).1.symm.trans (HalfLineC1.extend_coe _ t).symm
  have hDΦ : -fieldH v 1 x = deriv Φ K :=
    endpoint_deriv hΦ ((hasDerivWithinAt_fieldH v 0 x).const_sub 1) fun t => by
      rw [HalfLineC1.extend_coe, Fin.castSucc_zero, (hv t).2, sub_sub_cancel]
  change ![1 - fieldH v 0 x, fieldG v 0 x, -fieldH v 1 x, fieldG v 1 x] = _
  rw [(hv x).2, (hv x).1, hDΦ, hDΓ, sub_sub_cancel]

end GiantVortex.RightTail
end
