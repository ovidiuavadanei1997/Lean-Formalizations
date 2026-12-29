module

public import GiantVortex.HalfLineWeightedJetNorm
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Extensionality and linear evaluation for weighted half-line jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

theorem ext {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) {z u : Jet a w0 w1}
    (hv : ∀ x, value z x = value u x) (hd : ∀ x, velocity z x = velocity u x) : z = u := by
  apply Subtype.ext
  exact (WithLp.ext_iff 1).mpr (Prod.ext
    (BoundedContinuousFunction.ext (fun x => (mul_left_cancel₀ (h0 x)) (hv x)))
    (BoundedContinuousFunction.ext (fun x => (mul_left_cancel₀ (h1 x)) (hd x))))

theorem value_add {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (z u : Jet a w0 w1) :
    value (z + u) = value z + value u :=
  ContinuousMap.ext (fun _ => mul_add _ _ _)

theorem velocity_add {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (z u : Jet a w0 w1) :
    velocity (z + u) = velocity z + velocity u :=
  ContinuousMap.ext (fun _ => mul_add _ _ _)

theorem value_smul {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (t : ℝ) (z : Jet a w0 w1) :
    value (t • z) = t • value z :=
  ContinuousMap.ext (fun _ => mul_left_comm _ _ _)

theorem velocity_smul {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (t : ℝ) (z : Jet a w0 w1) :
    velocity (t • z) = t • velocity z :=
  ContinuousMap.ext (fun _ => mul_left_comm _ _ _)

theorem value_sub {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (z u : Jet a w0 w1) :
    value (z - u) = value z - value u :=
  ContinuousMap.ext (fun _ => mul_sub _ _ _)

theorem velocity_sub {a : ℝ} {w0 w1 : C(Ici a, ℝ)} (z u : Jet a w0 w1) :
    velocity (z - u) = velocity z - velocity u :=
  ContinuousMap.ext (fun _ => mul_sub _ _ _)

theorem ext_value {a : ℝ} {w0 w1 : C(Ici a, ℝ)}
    (h0 : ∀ x, w0 x ≠ 0) (h1 : ∀ x, w1 x ≠ 0) {z u : Jet a w0 w1}
    (hv : ∀ x, value z x = value u x) : z = u := by
  have heq : value z = value u := ContinuousMap.ext hv
  exact ext h0 h1 hv (fun x =>
    (((hasDerivWithinAt_extend_of_mem z.property x).congr_of_mem
      (fun t _ => congrArg (fun f : C(Ici a, ℝ) => extend f t) heq.symm) x.property).derivWithin
      (uniqueDiffOn_Ici a x x.property)).symm.trans
        ((hasDerivWithinAt_extend_of_mem u.property x).derivWithin (uniqueDiffOn_Ici a x x.property)))

theorem value_zero {a : ℝ} {w0 w1 : C(Ici a, ℝ)} :
    value (0 : Jet a w0 w1) = 0 := ContinuousMap.ext (fun _ => mul_zero _)

end GiantVortex.HalfLineC1
end
