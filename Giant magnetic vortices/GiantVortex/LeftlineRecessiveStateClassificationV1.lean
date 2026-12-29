module

public import GiantVortex.PrivateScalarWronskian
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Same-ODE classification from actual state traces

The four genuine position/velocity traces kill the actual constant Wronskian.
No finite quotient limit is assumed. The reference is positive on the whole
closed ray, so the actual zero quotient derivative gives the explicit common
amplitude at the endpoint, including amplitude zero. All derivative statements
retain their within-ray endpoint meanings.

The final ordinary parameter lemma produces compact positive amplitude bounds
from continuous positive common-point values. It needs no nonempty-set premise
and selects no physical solution family.
-/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.LeftlineRecessiveStateClassificationV1

open PrivateScalarWronskian

/-- Four actual zero traces, together with the actual common equation, force
the literal Wronskian to vanish throughout the declared closed ray. -/
theorem wronskian_eq_zero_of_zero_state_traces {c : ℝ}
    (p u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    (hu0 : Tendsto u atBot (𝓝 0)) (hup0 : Tendsto up atBot (𝓝 0))
    (hv0 : Tendsto v atBot (𝓝 0)) (hvp0 : Tendsto vp atBot (𝓝 0)) :
    ∀ x ∈ Iic c, wronskian u up v vp x = 0 := by
  have hW (x : ℝ) (hx : x ∈ Iic c) :
      wronskian u up v vp x = wronskian u up v vp c :=
    wronskian_eq_on_Iic p u up v vp hu hup hv hvp hx le_rfl
  have hzero : Tendsto (wronskian u up v vp) atBot (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => u x * vp x - up x * v x) atBot (𝓝 0) := by
      simpa only [zero_mul, sub_self] using (hu0.mul hvp0).sub (hup0.mul hv0)
    apply ht.congr
    intro x
    rfl
  have hconstant : Tendsto (wronskian u up v vp) atBot (𝓝 (wronskian u up v vp c)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => wronskian u up v vp c)
      atBot (𝓝 (wronskian u up v vp c))).congr'
    filter_upwards [eventually_le_atBot c] with x hx
    exact (hW x hx).symm
  have hc0 : wronskian u up v vp c = 0 := tendsto_nhds_unique hconstant hzero
  exact fun x hx => (hW x hx).trans hc0

/-- Actual vanishing states of the same scalar equation are proportional to
the positive reference, with unrestricted unique real amplitude and its
literal endpoint formula. Positivity of u(c) makes that amplitude positive. -/
theorem existsUnique_amplitude_of_zero_state_traces {c : ℝ}
    (p u up v vp : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hv : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hvp : ∀ x ∈ Iic c, HasDerivWithinAt vp (p x * v x) (Iic c) x)
    (hpos : ∀ x ∈ Iic c, 0 < v x)
    (hu0 : Tendsto u atBot (𝓝 0)) (hup0 : Tendsto up atBot (𝓝 0))
    (hv0 : Tendsto v atBot (𝓝 0)) (hvp0 : Tendsto vp atBot (𝓝 0)) :
    (∀ x ∈ Iic c,
      u x = (u c / v c) * v x ∧ up x = (u c / v c) * vp x) ∧
      (∃! A : ℝ, ∀ x ∈ Iic c, u x = A * v x ∧ up x = A * vp x) ∧
      (0 < u c → 0 < u c / v c) := by
  have hW := wronskian_eq_zero_of_zero_state_traces p u up v vp
    hu hup hv hvp hu0 hup0 hv0 hvp0
  have hqzero : ∀ x ∈ Iic c,
      HasDerivWithinAt (fun t : ℝ => u t / v t) 0 (Iic c) x := by
    intro x hx
    simpa only [hW x hx, neg_zero, zero_div] using
      quotient_hasDerivWithinAt u up v vp hu hv hx (hpos x hx).ne'
  have hqeq (x : ℝ) (hx : x ∈ Iic c) : u x / v x = u c / v c :=
    PrivateScalarRayLimits.eq_of_hasDerivWithinAt_zero_Iic
      (fun t : ℝ => u t / v t) hqzero hx le_rfl
  have hscale : ∀ x ∈ Iic c,
      u x = (u c / v c) * v x ∧ up x = (u c / v c) * vp x := by
    intro x hx
    have hn : v x ≠ 0 := (hpos x hx).ne'
    have hux : u x = (u c / v c) * v x := (div_eq_iff hn).mp (hqeq x hx)
    have hWx : u x * vp x - up x * v x = 0 := hW x hx
    have hp : (up x - (u c / v c) * vp x) * v x = 0 := by
      calc
        (up x - (u c / v c) * vp x) * v x = -(u x * vp x - up x * v x) := by
          rw [hux]
          ring
        _ = 0 := by rw [hWx, neg_zero]
    exact ⟨hux, sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)⟩
  refine ⟨hscale, ?_, fun huc => div_pos huc (hpos c le_rfl)⟩
  refine ⟨u c / v c, hscale, ?_⟩
  intro A hA
  have he : u c / v c = A := (div_eq_iff (hpos c le_rfl).ne').2 (hA c le_rfl).1
  exact he.symm

/-- Continuous positive common-point values produce a continuous amplitude
ratio and positive compact lower/upper bounds, even when J is empty.
No nonempty-set witness, assumed lower bound or physical choice is needed. -/
theorem continuous_ratio_compact_positive_bounds
    {A : Type*} [TopologicalSpace A] {J : Set A}
    (hJ : IsCompact J) (u0 v0 : A → ℝ)
    (hu : ContinuousOn u0 J) (hv : ContinuousOn v0 J)
    (hupos : ∀ a ∈ J, 0 < u0 a) (hvpos : ∀ a ∈ J, 0 < v0 a) :
    ContinuousOn (fun a : A => u0 a / v0 a) J ∧
      ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ a ∈ J, m ≤ u0 a / v0 a ∧ u0 a / v0 a ≤ M := by
  have hc : ContinuousOn (fun a : A => u0 a / v0 a) J :=
    hu.div hv (fun a ha => (hvpos a ha).ne')
  have hp (a : A) (ha : a ∈ J) : 0 < u0 a / v0 a := div_pos (hupos a ha) (hvpos a ha)
  have hci : ContinuousOn (fun a : A => (u0 a / v0 a)⁻¹) J :=
    hc.inv₀ (fun a ha => (hp a ha).ne')
  obtain ⟨U, hU⟩ := hJ.exists_bound_of_continuousOn hc
  obtain ⟨V, hV⟩ := hJ.exists_bound_of_continuousOn hci
  let M : ℝ := max U 1
  let N : ℝ := max V 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨hc, N⁻¹, M, inv_pos.mpr hN, hM, ?_⟩
  intro a ha
  have huA : u0 a / v0 a ≤ M := by
    have h := (hU a ha).trans (le_max_left U 1)
    simpa only [Real.norm_eq_abs, abs_of_pos (hp a ha)] using h
  have hvA : (u0 a / v0 a)⁻¹ ≤ N := by
    have h := (hV a ha).trans (le_max_left V 1)
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp a ha))] using h
  refine ⟨?_, huA⟩
  have hi := (inv_le_inv₀ hN (inv_pos.mpr (hp a ha))).2 hvA
  simpa only [inv_inv] using hi

end GiantVortex.LeftlineRecessiveStateClassificationV1

end
