module

public import GiantVortex.LinearAffineFixedPoint
public import GiantVortex.WeberActualFirstPrimitive
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! All-amplitude uniqueness is consumed only after actual raw membership
and integral recovery. Positions and actual within-ray velocities scale by
that same real amplitude, including zero. No division by the amplitude or
by an unknown scalar solution occurs. -/

public section

open Set Real
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineRawCoupledProportionalityV1

open WeberActualModelKernel

/-- The actual small coupled operator identifies a normalized fixed point
and every real-amplitude fixed point on the same genuine BCF carrier. -/
theorem coupled_fixedPoints_proportional {Y : ℝ}
    (H S M : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hH : ‖H‖ ≤ (1 / 4 : ℝ)) (hS : ‖S‖ ≤ (1 / 4 : ℝ))
    (hM : ‖M‖ ≤ (1 / 4 : ℝ))
    (u v : Ici Y →ᵇ ℝ) (A : ℝ)
    (hu : u = 1 + H ((S + M) u))
    (hv : v = A • (1 : Ici Y →ᵇ ℝ) + H ((S + M) v)) :
    v = A • u := by
  let T : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ) := H.comp (S + M)
  have hT : ‖T‖ ≤ (1 / 2 : ℝ) := by
    calc
      ‖T‖ ≤ ‖H‖ * ‖S + M‖ := H.opNorm_comp_le _
      _ ≤ ‖H‖ * (‖S‖ + ‖M‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_add_le S M) (norm_nonneg H)
      _ ≤ (1 / 4 : ℝ) * (1 / 4 + 1 / 4) := mul_le_mul hH (add_le_add hS hM)
        (add_nonneg (norm_nonneg S) (norm_nonneg M)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) := by norm_num
  have hscaled : A • u = A • (1 : Ici Y →ᵇ ℝ) + T (A • u) := by
    calc
      A • u = A • (1 + H ((S + M) u)) := congrArg (fun z : Ici Y →ᵇ ℝ => A • z) hu
      _ = _ := by rw [smul_add, map_smul]; rfl
  have hz : ‖v - A • u‖ ≤ 0 := by
    simpa only [sub_self, norm_zero, zero_mul, zero_add, mul_zero] using
      LinearAffineFixedPoint.norm_sub_affine_fixedPoints_le T T
        (A • (1 : Ici Y →ᵇ ℝ)) (A • (1 : Ici Y →ᵇ ℝ))
        v (A • u) hT hv hscaled
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

/-- After the recovered raw BCF enters the actual fixed-point equation,
actual normalized position formulas and true first jets give proportionality
of both positions and both velocities everywhere, including the endpoint. -/
theorem raw_coupled_positions_and_jets_proportional {Y d : ℝ}
    (H S M : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hH : ‖H‖ ≤ (1 / 4 : ℝ)) (hS : ‖S‖ ≤ (1 / 4 : ℝ))
    (hM : ‖M‖ ≤ (1 / 4 : ℝ)) (u v : Ici Y →ᵇ ℝ) (A : ℝ)
    (hu : u = 1 + H ((S + M) u))
    (hv : v = A • (1 : Ici Y →ᵇ ℝ) + H ((S + M) v))
    (D p ξ ξp ψ ψp ξone ξpone ψone ψpone : C(Iic (-Y), ℝ))
    (hD : ∀ y, 0 < D y)
    (hξ : ∀ y : Iic (-Y), ξ y / D y = A + exp (-d * y.val ^ 2) * S v (projIci Y (-y.val)))
    (hξone : ∀ y : Iic (-Y), ξone y / D y = 1 + exp (-d * y.val ^ 2) * S u (projIci Y (-y.val)))
    (hψ : ∀ y : Iic (-Y), ψ y = p y * v (projIci Y (-y.val)))
    (hψone : ∀ y : Iic (-Y), ψone y = p y * u (projIci Y (-y.val)))
    (hξjet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ξ) (ξp y) (Iic (-Y)) y.val)
    (hψjet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ψ) (ψp y) (Iic (-Y)) y.val)
    (hξonejet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ξone) (ξpone y) (Iic (-Y)) y.val)
    (hψonejet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ψone) (ψpone y) (Iic (-Y)) y.val) :
    v = A • u ∧ ∀ y : Iic (-Y),
      ξ y = A * ξone y ∧ ψ y = A * ψone y ∧
      ξp y = A * ξpone y ∧ ψp y = A * ψpone y := by
  have hvu := coupled_fixedPoints_proportional H S M hH hS hM u v A hu hv
  have hvpoint (r : Ici Y) : v r = A * u r := by rw [hvu]; rfl
  have hSvpoint (r : Ici Y) : S v r = A * S u r := by rw [hvu, map_smul]; rfl
  have hξpos : ∀ y : Iic (-Y), ξ y = A * ξone y := by
    intro y
    have hx := (div_eq_iff (hD y).ne').mp (hξ y)
    have hxone := (div_eq_iff (hD y).ne').mp (hξone y)
    rw [hx, hxone, hSvpoint]
    ring
  have hψpos : ∀ y : Iic (-Y), ψ y = A * ψone y := by
    intro y
    rw [hψ y, hψone y, hvpoint]
    ring
  refine ⟨hvu, ?_⟩
  intro y
  have hξscaled : HasDerivWithinAt (clamp ξ) (A * ξpone y) (Iic (-Y)) y.val := by
    apply ((hξonejet y).const_mul A).congr_of_mem _ y.property
    intro t ht
    change clamp ξ t = A * clamp ξone t
    rw [clamp_apply ξ ht, clamp_apply ξone ht]
    exact hξpos ⟨t, ht⟩
  have hψscaled : HasDerivWithinAt (clamp ψ) (A * ψpone y) (Iic (-Y)) y.val := by
    apply ((hψonejet y).const_mul A).congr_of_mem _ y.property
    intro t ht
    change clamp ψ t = A * clamp ψone t
    rw [clamp_apply ψ ht, clamp_apply ψone ht]
    exact hψpos ⟨t, ht⟩
  have hUnique := uniqueDiffOn_Iic (-Y) y y.property
  exact ⟨hξpos y, hψpos y,
    ((hξjet y).derivWithin hUnique).symm.trans (hξscaled.derivWithin hUnique),
    ((hψjet y).derivWithin hUnique).symm.trans (hψscaled.derivWithin hUnique)⟩

end GiantVortex.LeftlineRawCoupledProportionalityV1

end
