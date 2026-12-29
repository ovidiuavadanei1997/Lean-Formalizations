module

public import GiantVortex.RadialDirectSelection
public import GiantVortex.RadialDirectMagCap
public import GiantVortex.RadialDirectWeak
public import GiantVortex.RadialDirectTrace
public import GiantVortex.RadialDirectFatou
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No boundary condition at infinity is assumed of the limit.
The cost of a magnetic rise passes to the limit before using the energy traces. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialDirect

theorem magnetic_limit {a : ℝ → ℝ} {v : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {B : ℝ}
    (ht : ∀ r ∈ Ioi (0 : ℝ), Tendsto (fun i => v i r) atTop (𝓝 (a r)))
    (he : Tendsto e atTop (𝓝 0))
    (ho : ∀ i, ∀ r : ℝ, 0 < r → (v i r - 1)^2 ≤ 2 * r^2 * B)
    (hu : ∀ i, ∀ s t : ℝ, 0 < s → s < t →
      (max (v i t - v i s) 0)^2 ≤ 2 * t * (t - s) * e i) :
    Tendsto a (𝓝[>] 0) (𝓝 1) ∧ AntitoneOn a (Ioi 0) := by
  constructor
  · have hb : ∀ r ∈ Ioi (0 : ℝ), (a r - 1)^2 ≤ 2 * r^2 * B :=
      fun r hr => le_of_tendsto' (((ht r hr).sub_const 1).pow 2) (fun i => ho i r hr)
    have hlim : Tendsto (fun r : ℝ => 2 * r^2 * B) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ((hid.pow 2).const_mul 2).mul_const B
    have hz : Tendsto (fun r => (a r - 1)^2) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
        (mem_of_superset self_mem_nhdsWithin hb) hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hz.sqrt
  · intro s hs t ht' hst
    rcases hst.eq_or_lt with heq | hlt
    · exact le_of_eq (congrArg a heq.symm)
    have h := le_of_tendsto_of_tendsto'
      ((((ht t ht').sub (ht s hs)).max (tendsto_const_nhds (x := (0 : ℝ)))).pow 2)
      (he.const_mul (2 * t * (t - s))) (fun i => hu i s t hs hlt)
    rw [mul_zero] at h
    have heq := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq heq)

end GiantVortex.RadialDirect
end
