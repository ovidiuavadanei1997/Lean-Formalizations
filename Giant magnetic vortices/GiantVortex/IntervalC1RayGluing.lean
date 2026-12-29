module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Piecewise

/-! Gluing a closed-interval first jet to a ray first jet at a matching endpoint. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.IntervalC1RayGluing

/-- Matched endpoint values make the left-selected piecewise function equal the right
function on its entire closed ray. -/
theorem ite_le_eq_right {f g : ℝ → ℝ} {T x : ℝ}
    (hmatch : f T = g T) (hx : T ≤ x) :
    (if x ≤ T then f x else g x) = g x :=
  if h : x ≤ T then (ite_eq_left h).trans ((le_antisymm hx h) ▸ hmatch)
  else ite_eq_right h

/-- Matching continuous functions glue continuously across the closed endpoint. -/
theorem continuousOn_ite_le {K T : ℝ} (hKT : K ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc K T)) (hg : ContinuousOn g (Ici T))
    (hmatch : f T = g T) :
    ContinuousOn (fun x => if x ≤ T then f x else g x) (Ici K) := by
  simpa only [Icc_union_Ici_eq_Ici hKT] using
    (hf.congr (fun x hx => ite_eq_left hx.2)).union_of_isClosed
      (hg.congr (fun x hx => ite_le_eq_right hmatch hx)) isClosed_Icc isClosed_Ici

/-- Matching both jets gives the derivative on the entire glued closed ray. -/
theorem hasDerivWithinAt_ite_le {K T : ℝ} (hKT : K ≤ T) {f fp g gp : ℝ → ℝ}
    (hf : ∀ x ∈ Icc K T, HasDerivWithinAt f (fp x) (Icc K T) x)
    (hg : ∀ x ∈ Ici T, HasDerivWithinAt g (gp x) (Ici T) x)
    (hmatch : f T = g T) (hjet : fp T = gp T) {x : ℝ} (hx : x ∈ Ici K) :
    HasDerivWithinAt (fun y => if y ≤ T then f y else g y)
      (if x ≤ T then fp x else gp x) (Ici K) x :=
  have hl : ∀ y ∈ Icc K T, HasDerivWithinAt
      (fun z => if z ≤ T then f z else g z) (fp y) (Icc K T) y :=
    fun y hy => (hf y hy).congr_of_mem (fun z hz => ite_eq_left hz.2) hy
  have hr : ∀ y ∈ Ici T, HasDerivWithinAt
      (fun z => if z ≤ T then f z else g z) (gp y) (Ici T) y :=
    fun y hy => (hg y hy).congr_of_mem (fun z hz => ite_le_eq_right hmatch hz) hy
  if hlt : x < T then
    ((hl x ⟨hx, hlt.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)))).congr_deriv
      (ite_eq_left hlt.le).symm
  else if heq : x = T then by
    simpa only [heq, ite_eq_left le_rfl, Icc_union_Ici_eq_Ici hKT] using
      (hl T ⟨hKT, le_rfl⟩).union ((hr T le_rfl).congr_deriv hjet.symm)
  else
    have hgt : T < x := lt_of_not_ge (fun h => heq (le_antisymm h (le_of_not_gt hlt)))
    ((hr x hgt.le).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hgt))).congr_deriv
      (ite_eq_right (not_le.mpr hgt)).symm

end GiantVortex.IntervalC1RayGluing
end
