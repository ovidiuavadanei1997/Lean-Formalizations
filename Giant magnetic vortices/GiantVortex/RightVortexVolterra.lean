module

public import GiantVortex.RightControlCanonical
import GiantVortex.ExteriorBesselLinearPair

/-! The two shifted Bessel coefficients and the forward equations for the
physical tail, in the coordinates of the radial chart of Lemma 8.5. -/

public section
open Set MeasureTheory GiantVortex.PairedHalfLineC2
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {n : ℕ}

/-- Both normalized recessive terms in the identification of the vortex tail. -/
theorem vortex_mode_identities (hn : 0 < n) (R : Ioi (0 : ℝ)) (a b : ℝ)
    (β : Ioo (0 : ℝ) 4) (y : Ici (K : ℝ)) :
    (n : ℝ) / ((R : ℝ) + (y : ℝ)) *
      (exteriorMagneticCoefficient n hn R a *
        exteriorMagneticDecay (exteriorRadialCoordinate R K y)) =
      a * mode (some (R : ℝ)) (Real.sqrt 2) 1 y ∧
    exteriorScalarCoefficient β R b * exteriorScalarDecay β (exteriorRadialCoordinate R K y) =
      b * mode (some (R : ℝ)) (Real.sqrt (2 * (β : ℝ))) 0 y :=
  ⟨by simpa only [mode, Fin.val_one, pow_one] using
      ModifiedBessel.magnetic_linear_term_eq_integral n hn R K a y,
   by simpa only [mode, Fin.val_zero, pow_zero, one_mul] using
      ModifiedBessel.scalar_linear_term_eq_integral β R K b y⟩

private theorem row_of_exterior {Y : ℝ} (y : Ici Y) {k F : ℝ → ℝ} {f : Ici Y → ℝ} (c : ℝ)
    (hi : Integrable f (Measure.comap (fun s : Ici Y => (s : ℝ)) volume))
    (he : ∀ s : Ici Y, c * f s = if (y : ℝ) ≤ (s : ℝ) then k s * F s else 0) :
    row k F y (c * ∫ s : Ici Y, f s ∂Measure.comap (fun s : Ici Y => (s : ℝ)) volume) :=
  ⟨(HalfLineSubtypeIntegral.integrable_forward_iff_Ici Y y (fun t => k t * F t)).mp
      ((hi.const_mul c).congr (Filter.Eventually.of_forall he)),
    (integral_const_mul c f).symm.trans
      ((integral_congr_ae (Filter.Eventually.of_forall he)).trans
        (HalfLineSubtypeIntegral.integral_forward_eq_Ici Y y (fun t => k t * F t)))⟩

/-- The physical exterior fixed point solves the chart equation on the very
same closed ray, with absolute convergence of both rows. -/
theorem volterra_of_exterior {hn : 0 < n} {R : Ioi (0 : ℝ)} {a b : ℝ}
    {v : ExteriorC2Space β K}
    (h : ExteriorVolterraRelation n hn R (exteriorMagneticCoefficient n hn R a)
      (exteriorScalarCoefficient β R b) v v) :
    volterra (some (R : ℝ)) (a,b) v v := by
  intro y
  obtain ⟨hG, hH⟩ := vortex_mode_identities hn R a b β y
  rw [← exteriorMagneticRaw_normalized n hn R v y, (h y).2.2.1, mul_add, hG,
    add_sub_cancel_left, (h y).2.2.2, hH, sub_sub_cancel_left, ← neg_one_mul]
  refine ⟨row_of_exterior y _ (h y).1 (fun s => ?_),
    row_of_exterior y _ (h y).2.1 (fun s => ?_)⟩
  · simp only [exterior_magnetic_integrand_normalized, exterior_normalized_magnetic_kernel_literal,
      kernel, source, Fin.val_one, pow_one, HalfLineC1.extend_coe]
  · simp only [exterior_scalar_integrand_normalized, exterior_scalar_kernel_literal,
      kernel, source, Fin.val_zero, pow_zero, one_mul, HalfLineC1.extend_coe,
      neg_one_mul, neg_ite, neg_zero, mul_neg]

end GiantVortex.RightTail
end
