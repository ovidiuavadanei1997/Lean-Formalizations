module

public import GiantVortex.ContinuousIntervalMixedResponse
public import GiantVortex.ScalarMixedEndpointAdjustment
import Mathlib.Tactic.Ring

/-! Exact rank-one identity on the intrinsic jet carrier. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ScalarMixedRankOneIdentity
open ScalarMixedGreenCalculus IntervalC1

theorem response_difference {K T x ε : ℝ} {d ell F : ℝ → ℝ}
    (hd : ContinuousOn d (Icc K T)) (hell : ContinuousOn ell (Icc K T))
    (hF : ContinuousOn F (Icc K T)) (hx : x ∈ Icc K T) :
    response (fun t => d t + ε * ell t) ell F K T x - response d ell F K T x =
      (-ε * (∫ s in K..T, ell s * F s)) * ell x := by
  have hi : IntervalIntegrable (fun s => ell s * F s) volume K x :=
    ((hell.mul hF).mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have hj : IntervalIntegrable (fun s => ell s * F s) volume x T := ((hell.mul hF).mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
  have hdj : IntervalIntegrable (fun s => d s * F s) volume x T := ((hd.mul hF).mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2
  have hadd : (∫ s in x..T, (d s + ε * ell s) * F s) = (∫ s in x..T, d s * F s) + ε * (∫ s in x..T, ell s * F s) := by
    simp only [add_mul, mul_assoc]
    rw [intervalIntegral.integral_add hdj (hj.const_mul ε), intervalIntegral.integral_const_mul]
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi hj
  unfold response
  rw [hadd]
  calc
    _ = -ε * ell x * ((∫ s in K..x, ell s * F s) + ∫ s in x..T, ell s * F s) := by ring
    _ = _ := by rw [hsum]; ring

/-- The exact kernel perturbation is rank one simultaneously in both intrinsic coordinates. -/
theorem mixedIntegralOperator_difference {K T : ℝ} (hKT : K < T)
    (d ell : Jet K T) (ε : ℝ) (F : C(Icc K T, ℝ)) :
    mixedIntegralOperator hKT (d + ε • ell) ell F - mixedIntegralOperator hKT d ell F =
      (-ε * ∫ s in K..T, IccExtend hKT.le (value ell) s * IccExtend hKT.le F s) • ell := by
  apply ext_value hKT
  intro x
  have h := response_difference (ε := ε) ((value d).continuous.Icc_extend' (h := hKT.le)).continuousOn ((value ell).continuous.Icc_extend' (h := hKT.le)).continuousOn (F.continuous.Icc_extend' (h := hKT.le)).continuousOn x.property
  change response (IccExtend hKT.le (value (d + ε • ell)))
    (IccExtend hKT.le (value ell)) (IccExtend hKT.le F) K T x -
    response (IccExtend hKT.le (value d)) (IccExtend hKT.le (value ell))
      (IccExtend hKT.le F) K T x = _
  change response (fun t => IccExtend hKT.le (value d) t + ε * IccExtend hKT.le (value ell) t)
    (IccExtend hKT.le (value ell)) (IccExtend hKT.le F) K T x -
    response (IccExtend hKT.le (value d)) (IccExtend hKT.le (value ell))
      (IccExtend hKT.le F) K T x =
    (-ε * ∫ s in K..T, IccExtend hKT.le (value ell) s * IccExtend hKT.le F s) * value ell x
  simpa only [IccExtend_of_mem hKT.le (value ell) x.property] using h

/-- Scaling the common rank-one mode contributes exactly two scalar factors. -/
theorem rank_one_smul {K T : ℝ} (hKT : K ≤ T) (ell : Jet K T)
    (D k : ℝ) (F : C(Icc K T, ℝ)) :
    (k * ∫ s in K..T, IccExtend hKT (value (D • ell)) s * IccExtend hKT F s) • (D • ell) =
      (k * D ^ 2 * ∫ s in K..T, IccExtend hKT (value ell) s * IccExtend hKT F s) • ell := by
  have hi : (∫ s in K..T, IccExtend hKT (value (D • ell)) s * IccExtend hKT F s) =
      D * ∫ s in K..T, IccExtend hKT (value ell) s * IccExtend hKT F s := by
    change (∫ s in K..T, (D * IccExtend hKT (value ell) s) * IccExtend hKT F s) = _
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hi, smul_smul]
  congr 1; ring

end GiantVortex.ScalarMixedRankOneIdentity
end
