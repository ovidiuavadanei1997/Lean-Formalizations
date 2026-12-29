module

public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact

public section

open Set

namespace GiantVortex.FiniteWeberVolterra

@[expose] noncomputable def intervalExtend {a b : ℝ} (hab : a ≤ b)
    (f : C(Icc a b, ℝ)) : ℝ → ℝ := IccExtend hab f

theorem continuous_intervalExtend {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    Continuous (intervalExtend hab f) := by
  exact f.continuous.Icc_extend'

theorem intervalExtend_apply {a b x : ℝ} (hab : a ≤ b)
    (f : C(Icc a b, ℝ)) (hx : x ∈ Icc a b) : intervalExtend hab f x = f ⟨x, hx⟩ := by
  exact IccExtend_of_mem hab f hx

theorem abs_intervalExtend_le {a b : ℝ} (hab : a ≤ b)
    (f : C(Icc a b, ℝ)) (x : ℝ) : |intervalExtend hab f x| ≤ ‖f‖ := by
  exact f.norm_coe_le_norm (projIcc a b hab x)

theorem intervalExtend_add {a b : ℝ} (hab : a ≤ b) (f g : C(Icc a b, ℝ)) :
    intervalExtend hab (f + g) = fun x => intervalExtend hab f x + intervalExtend hab g x := by
  rfl

theorem intervalExtend_smul {a b : ℝ} (hab : a ≤ b) (c : ℝ) (f : C(Icc a b, ℝ)) :
    intervalExtend hab (c • f) = fun x => c * intervalExtend hab f x := by
  rfl

end GiantVortex.FiniteWeberVolterra

end
