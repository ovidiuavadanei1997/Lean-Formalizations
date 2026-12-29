module

public import GiantVortex.RadialMinimizerOriginL2
public import GiantVortex.PositiveRayContinuousLp
public import GiantVortex.ReflectedScalarGraphIntegral
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import Mathlib.Tactic.FunProp

/-! Both scalar graph components belong to L² on every nonnegative translated tail, for every degree at least two. -/

public section
open Set MeasureTheory
namespace GiantVortex.RadialOrigin

theorem scalar_tail_memLp_of_minimum {n : ℕ} {β L : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hL : 0 ≤ L) :
    let R := radialMagneticRadius hn hβ hU hmin
    MemLp (fun η => (1 + η ^ 2) * (if η < R then U.1 (R - η) else 0)) 2
      (volume.restrict (Ioi L)) ∧
    MemLp (fun η => if η < R then deriv (deriv U.1) (R - η) else 0) 2
      (volume.restrict (Ioi L)) := by
  intro R
  have hlocal := (scalar_origin_traces_and_memLp_of_minimum hn hβ hU hmin).2.2 R
    ((radialMagneticRadius_characterization hn hβ hU hmin R).mpr rfl).1
  have hsub : Ioc (0 : ℝ) (R - L) ⊆ Icc 0 R :=
    fun r hr => ⟨hr.1.le, hr.2.trans (sub_le_self R hL)⟩
  have hw : MemLp (fun r => (1 + (R - r) ^ 2) * U.1 r) 2 (volume.restrict (Icc 0 R)) :=
    RadialVariation.continuous_mul_memLp_two_Icc (by fun_prop) hlocal.1
  have href := IntervalCalculus.scalar_graph_reflection U.1 (deriv (deriv U.1)) R L
    (hw.mono_measure (Measure.restrict_mono_set volume hsub))
    (hlocal.2.2.mono_measure (Measure.restrict_mono_set volume hsub))
  exact ⟨href.1.mono_measure (Measure.restrict_mono_set volume Ioi_subset_Ici_self),
    href.2.1.mono_measure (Measure.restrict_mono_set volume Ioi_subset_Ici_self)⟩

end GiantVortex.RadialOrigin
end
