module

public import GiantVortex.IntervalJetCalculus
public import GiantVortex.ScalarMixedGreenCalculus

/-! Intrinsic C1 packaging of the literal split integral for two interval jets.
No differential equation or nonvanishing condition is assumed in this construction. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1

/-- The explicit split first jet is continuous for continuous input jets. -/
theorem continuousOn_mixed_responseJet {K T : ℝ} {d dp ell ellp F : ℝ → ℝ}
    (hd : ContinuousOn d (Icc K T)) (hdp : ContinuousOn dp (Icc K T))
    (hell : ContinuousOn ell (Icc K T)) (hellp : ContinuousOn ellp (Icc K T))
    (hF : ContinuousOn F (Icc K T)) :
    ContinuousOn (ScalarMixedGreenCalculus.responseJet d dp ell ellp F K T) (Icc K T) := by
  exact (hdp.neg.mul (FiniteWeberVolterra.primitive_continuousOn_right (hell.mul hF))).sub
    (hellp.mul (FiniteWeberVolterra.primitive_continuousOn_left (hd.mul hF)))

/-- A clamped value and velocity retain the intrinsic derivative on the interval. -/
theorem hasDerivWithinAt_clamped_jet {K T : ℝ} (hKT : K ≤ T)
    (z : Jet K T) {x : ℝ} (hx : x ∈ Icc K T) :
    HasDerivWithinAt (IccExtend hKT (value z))
      (IccExtend hKT (velocity z) x) (Icc K T) x := by
  simpa only [IccExtend_of_mem hKT (velocity z) hx] using
    hasDerivWithinAt_IccExtend_value hKT z ⟨x, hx⟩

/-- The literal split integral, packaged with its continuous first derivative. -/
@[expose] def mixedIntegralResponse {K T : ℝ} (hKT : K ≤ T)
    (d ell : Jet K T) (F : C(Icc K T, ℝ)) : Jet K T :=
  let d0 := IccExtend hKT (value d)
  let dp0 := IccExtend hKT (velocity d)
  let ell0 := IccExtend hKT (value ell)
  let ellp0 := IccExtend hKT (velocity ell)
  let F0 := IccExtend hKT F
  let hd := fun x hx => hasDerivWithinAt_clamped_jet hKT d (x := x) hx
  let hell := fun x hx => hasDerivWithinAt_clamped_jet hKT ell (x := x) hx
  let hF : ContinuousOn F0 (Icc K T) := (F.continuous.Icc_extend' (h := hKT)).continuousOn
  ofFunctions (ScalarMixedGreenCalculus.response d0 ell0 F0 K T)
    (ScalarMixedGreenCalculus.responseJet d0 dp0 ell0 ellp0 F0 K T)
    (ScalarMixedGreenCalculus.continuousOn_response hd hell hF)
    (continuousOn_mixed_responseJet
      (value d).continuous.Icc_extend'.continuousOn
      (velocity d).continuous.Icc_extend'.continuousOn
      (value ell).continuous.Icc_extend'.continuousOn
      (velocity ell).continuous.Icc_extend'.continuousOn hF)
    (fun _ hx => ScalarMixedGreenCalculus.hasDerivWithinAt_response hd hell hF hx)

/-- Evaluation of the constructed intrinsic value is the literal split integral. -/
theorem value_mixedIntegralResponse {K T : ℝ} (hKT : K ≤ T)
    (d ell : Jet K T) (F : C(Icc K T, ℝ)) (x : Icc K T) :
    value (mixedIntegralResponse hKT d ell F) x =
      ScalarMixedGreenCalculus.response (IccExtend hKT (value d))
        (IccExtend hKT (value ell)) (IccExtend hKT F) K T x := rfl

/-- The split integral depends additively on its continuous forcing. -/
theorem mixedIntegralResponse_add {K T : ℝ} (hKT : K < T)
    (d ell : Jet K T) (F G : C(Icc K T, ℝ)) :
    mixedIntegralResponse hKT.le d ell (F + G) =
      mixedIntegralResponse hKT.le d ell F + mixedIntegralResponse hKT.le d ell G := by
  apply ext_value hKT
  exact fun x => ScalarMixedGreenCalculus.response_add
    ((((value ell).continuous.Icc_extend' (h := hKT.le)).mul
      (F.continuous.Icc_extend' (h := hKT.le))).intervalIntegrable K x)
    ((((value ell).continuous.Icc_extend' (h := hKT.le)).mul
      (G.continuous.Icc_extend' (h := hKT.le))).intervalIntegrable K x)
    ((((value d).continuous.Icc_extend' (h := hKT.le)).mul
      (F.continuous.Icc_extend' (h := hKT.le))).intervalIntegrable x T)
    ((((value d).continuous.Icc_extend' (h := hKT.le)).mul
      (G.continuous.Icc_extend' (h := hKT.le))).intervalIntegrable x T)

/-- Scalar multiplication of the forcing commutes with the split integral. -/
theorem mixedIntegralResponse_smul {K T : ℝ} (hKT : K < T)
    (d ell : Jet K T) (c : ℝ) (F : C(Icc K T, ℝ)) :
    mixedIntegralResponse hKT.le d ell (c • F) = c • mixedIntegralResponse hKT.le d ell F := by
  apply ext_value hKT
  exact fun x => ScalarMixedGreenCalculus.response_const_mul
    (IccExtend hKT.le (value d)) (IccExtend hKT.le (value ell))
    (IccExtend hKT.le F) K T x c

/-- The literal split response as a linear map on continuous interval forcings. -/
@[expose] def mixedIntegralOperator {K T : ℝ} (hKT : K < T)
    (d ell : Jet K T) : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T where
  toFun := mixedIntegralResponse hKT.le d ell
  map_add' := mixedIntegralResponse_add hKT d ell
  map_smul' := mixedIntegralResponse_smul hKT d ell

end GiantVortex.IntervalC1
end
