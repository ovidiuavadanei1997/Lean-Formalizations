module

public import GiantVortex.LeftlineRawSourceProportionalityV1
public import GiantVortex.LeftlineRawJacobiRayRestrictionV1
public import GiantVortex.LeftlineGlobalLimitsTailRestrictionV1

/-! Every actual global raw Jacobi solution at the same source cutoff has
all four Cauchy coordinates proportional to the constructed mode. Only the
literal finite physical scalar trace and BOTH magnetic traces are raw data. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.LeftlineGlobalRawSourceProportionalityV1

open WeberActualModelKernel PrivateGaussianMoments

/-- Natural source data identify EVERY unrestricted global classical raw
solution with the SAME actual mode on the whole closed tail. Finite amplitude
zero is included; raw tail jets and limits are PRODUCED from the global data. -/
theorem global_raw_positions_and_jets_proportional_of_actual_source_data
    {Y klo k L B Cr Q δ CK A : ℝ}
    (hY : 1 ≤ Y) (hklo : 0 < klo) (hk : k ∈ Icc klo 2)
    (hL : 0 < L) (hB : 0 ≤ B) (hCr : 0 ≤ Cr) (hδ : 0 < δ) (hCK : 0 ≤ CK)
    (hcut1 : (max |4 * ((klo - 1) / 2)| |4 * (1 / 2 : ℝ)| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * ((klo - 1) / 2) - 1| |2 * (1 / 2 : ℝ) - 1| + 2) / klo ≤ Y ^ 2)
    (D E V c dc r h0 p p1 q σ : C(Iic (-Y), ℝ))
    (hDjets : ∀ y : Iic (-Y),
      HasDerivWithinAt (clamp D) (E y) (Iic (-Y)) y.val ∧
      HasDerivWithinAt (clamp E) (V y * D y) (Iic (-Y)) y.val)
    (hDnormal : Tendsto (fun y : Iic (-Y) => D y /
      (rpow |y.val| ((k - 1) / 2) * exp (-k * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)))
    (hDlower : ∀ y : Iic (-Y), L * density ((k - 1) / 2) (k / 2) (-y.val) ≤ D y)
    (hh0pos : ∀ y, 0 < h0 y) (hppos : ∀ y, 0 < p y)
    (hh0 : IntegrableOn (clamp h0) (Iic (-Y)))
    (hth0 : IntegrableOn (fun t : ℝ => t * clamp h0 t) (Iic (-Y)))
    (hrpos : ∀ y, 0 ≤ r y)
    (hrbound : ∀ y : Iic (-Y), r y ≤ (Cr / |y.val|) * h0 y)
    (hdcD : ∀ y, dc y * D y = h0 y)
    (hpGreen : ∀ y : Iic (-Y), p y = ∫ t : ℝ in Iic y.val, (y.val - t) * clamp h0 t)
    (hp1Green : ∀ y : Iic (-Y), p1 y = ∫ t : ℝ in Iic y.val, clamp h0 t)
    (hqD : ∀ y, q y * D y = c y * p y)
    (hσ : ∀ y, σ y * h0 y = r y * p y)
    (hDcp : ∀ y : Iic (-Y), |D y * c y * p y| ≤ B *
      density (4 * ((k - 1) / 2)) (2 * k) (-y.val))
    (hqGaussian : ∀ y : Iic (-Y), |q y| ≤ Q * exp (-(2 * δ) * y.val ^ 2))
    (hK : ∀ x t : ℝ, x ≤ -Y → t ≤ -Y → kernel D x t ≤ CK)
    (H S M : (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ))
    (hHnorm : ‖H‖ ≤ (1 / 4 : ℝ)) (hSnorm : ‖S‖ ≤ (1 / 4 : ℝ))
    (hMnorm : ‖M‖ ≤ (1 / 4 : ℝ))
    (hSform : ∀ (F : Ici Y →ᵇ ℝ) (z : Ici Y), S F z = ∫ t : ℝ in Ici 0,
      LeftlineDampedScalarRowV1.dampedScalarRow D q δ z (projIci 0 t) * F (projIci Y (Y + t)))
    (hHform : ∀ (F : Ici Y →ᵇ ℝ) (z : Ici Y), H F z = ∫ t : ℝ in Ici 0,
      DampedMagneticGreen.dampedMagneticRow hY h0 p hppos δ z (projIci 0 t) * F (projIci Y (Y + t)))
    (hMform : ∀ (F : Ici Y →ᵇ ℝ) (z : Ici Y), M F z =
      (clamp σ (-z.val) * exp (δ * z.val ^ 2)) * F z)
    (u : Ici Y →ᵇ ℝ) (hu : u = 1 + H ((S + M) u))
    (ξone ξpone ψone ψpone : C(Iic (-Y), ℝ))
    (hξone : ∀ y : Iic (-Y), ξone y = D y *
      (1 + exp (-δ * y.val ^ 2) * S u (projIci Y (-y.val))))
    (hψone : ∀ y : Iic (-Y), ψone y = p y * u (projIci Y (-y.val)))
    (hξonejet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ξone) (ξpone y) (Iic (-Y)) y.val)
    (hψonejet : ∀ y : Iic (-Y), HasDerivWithinAt (clamp ψone) (ψpone y) (Iic (-Y)) y.val)
    (β : Ioo (0 : ℝ) 4) (hPhysical : k = sqrt (β : ℝ))
    (hcoeff : ∀ y : Iic (-Y),
      V y = (interfaceOrbit β).2 y.val ^ 2 + (β : ℝ) *
        (3 * (interfaceOrbit β).1 y.val ^ 2 - 1) ∧
      c y = 2 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      dc y = 4 * (interfaceOrbit β).2 y.val * (interfaceOrbit β).1 y.val ∧
      r y = 2 * (interfaceOrbit β).1 y.val ^ 2)
    (U : (ℝ → ℝ) × (ℝ → ℝ)) (hU : InterfaceJacobiSolution β U)
    (hξnormal : Tendsto (fun y : ℝ => U.1 y /
      (rpow |y| ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * y ^ 2 / 2)))
      atBot (𝓝 A))
    (hψzero : Tendsto U.2 atBot (𝓝 (0 : ℝ)))
    (hψpzero : Tendsto (deriv U.2) atBot (𝓝 (0 : ℝ))) :
    ∀ y : Iic (-Y), U.1 y.val = A * ξone y ∧ U.2 y.val = A * ψone y ∧
      deriv U.1 y.val = A * ξpone y ∧ deriv U.2 y.val = A * ψpone y := by
  obtain ⟨ξ, ξp, ψ, ψp, hrest⟩ :=
    LeftlineRawJacobiRayRestrictionV1.exists_actual_closed_ray_restriction hU (-Y) V c dc r hcoeff
  let Mref : ℝ → ℝ := fun y =>
    rpow |y| ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * y ^ 2 / 2)
  have hlimits := LeftlineGlobalLimitsTailRestrictionV1.actual_global_limits_restrict_to_tail
    ξ ψ ψp Mref U (fun y => ⟨(hrest y).1.1, (hrest y).1.2.1, (hrest y).1.2.2.2⟩)
    hξnormal hψzero hψpzero
  have hξnormalK : Tendsto (fun y : Iic (-Y) => ξ y /
      (rpow |y.val| ((k - 1) / 2) * exp (-k * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 A) := by
    simpa only [Mref, hPhysical] using hlimits.1
  have hprop := LeftlineRawSourceProportionalityV1.raw_tail_positions_and_jets_proportional_of_actual_source_data
    hY hklo hk hL hB hCr hδ hCK hcut1 hcut2
    D E V c dc r h0 p p1 q σ hDjets hDnormal hDlower hh0pos hppos hh0 hth0 hrpos hrbound
    hdcD hpGreen hp1Green hqD hσ hDcp hqGaussian hK H S M hHnorm hSnorm hMnorm hSform hHform hMform
    u hu ξone ξpone ψone ψpone hξone hψone hξonejet hψonejet
    ξ ξp ψ ψp (fun y => (hrest y).2) hξnormalK hlimits.2.1 hlimits.2.2
  intro y
  exact ⟨(hrest y).1.1.symm.trans (hprop y).1,
    (hrest y).1.2.1.symm.trans (hprop y).2.1,
    (hrest y).1.2.2.1.symm.trans (hprop y).2.2.1,
    (hrest y).1.2.2.2.symm.trans (hprop y).2.2.2⟩

end GiantVortex.LeftlineGlobalRawSourceProportionalityV1

end
