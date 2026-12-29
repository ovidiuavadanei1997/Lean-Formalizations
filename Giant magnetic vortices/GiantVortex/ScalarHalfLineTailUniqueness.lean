module

public import GiantVortex.ScalarMixedInteriorUniqueness
import Mathlib.Tactic.Ring

/-! Whole-ray uniqueness after classification of the homogeneous tails.
All conditions on competing solutions are explicit; tail multiples are supplied by the
separate unrestricted Weber-basis classification at actual applications. -/

public section
open Set
namespace GiantVortex.ScalarHalfLineTailUniqueness

/-- Finite mixed uniqueness and the common nonzero tail determine the whole first jet. -/
theorem eq_on_ray_of_tail_multiples {K T a b : ℝ} (hKT : K < T)
    {V F d dp u up v vp : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (hd : ∀ x ∈ Ioo K T, HasDerivAt d (dp x) x)
    (hdp : ∀ x ∈ Ioo K T, HasDerivAt dp (V x * d x) x)
    (hne : ∀ x ∈ Icc K T, d x ≠ 0)
    (huc : ContinuousOn u (Ici K)) (hupc : ContinuousOn up (Ici K))
    (hvc : ContinuousOn v (Ici K)) (hvpc : ContinuousOn vp (Ici K))
    (hu : ∀ x ∈ Ici K, HasDerivWithinAt u (up x) (Ici K) x)
    (hup : ∀ x ∈ Ico K T, HasDerivWithinAt up (V x * u x + F x) (Ico K T) x)
    (hv : ∀ x ∈ Ici K, HasDerivWithinAt v (vp x) (Ici K) x)
    (hvp : ∀ x ∈ Ico K T, HasDerivWithinAt vp (V x * v x + F x) (Ico K T) x)
    (hK : u K = v K)
    (hutail : ∀ x ∈ Ici T, u x = a * d x ∧ up x = a * dp x)
    (hvtail : ∀ x ∈ Ici T, v x = b * d x ∧ vp x = b * dp x) :
    ∀ x ∈ Ici K, u x = v x ∧ up x = vp x :=
  have hT : u T * dp T - up T * d T = v T * dp T - vp T * d T := by
    rw [(hutail T le_rfl).1, (hutail T le_rfl).2,
      (hvtail T le_rfl).1, (hvtail T le_rfl).2]
    ring
  have hfinite := ScalarMixedInteriorUniqueness.mixed_solution_unique hKT
    hdc hdpc (huc.mono (fun _ hx => hx.1)) (hupc.mono (fun _ hx => hx.1))
    (hvc.mono (fun _ hx => hx.1)) (hvpc.mono (fun _ hx => hx.1)) hd hdp
    (fun x hx => (hu x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
    (fun x hx => (hup x ⟨hx.1.le, hx.2⟩).hasDerivAt (Ico_mem_nhds_iff.mpr hx))
    (fun x hx => (hv x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
    (fun x hx => (hvp x ⟨hx.1.le, hx.2⟩).hasDerivAt (Ico_mem_nhds_iff.mpr hx)) hne hK hT
  have hab : a = b := mul_right_cancel₀ (hne T ⟨hKT.le, le_rfl⟩)
    ((hutail T le_rfl).1.symm.trans ((hfinite T ⟨hKT.le, le_rfl⟩).1.trans (hvtail T le_rfl).1))
  fun x hx => if hxt : x ≤ T then hfinite x ⟨hx, hxt⟩ else
    have hxT : T ≤ x := (lt_of_not_ge hxt).le
    ⟨(hutail x hxT).1.trans ((congrArg (fun z => z * d x) hab).trans (hvtail x hxT).1.symm),
      (hutail x hxT).2.trans ((congrArg (fun z => z * dp x) hab).trans (hvtail x hxT).2.symm)⟩

end GiantVortex.ScalarHalfLineTailUniqueness
end
