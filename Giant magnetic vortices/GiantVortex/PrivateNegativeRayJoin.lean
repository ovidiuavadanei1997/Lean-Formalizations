module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Interval.Set.LinearOrder

/-! A literal join and its actual derivative. The matching derivative is
proved from the two one-sided jets; no differentiable gluing premise is used. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateNegativeRayJoin

variable {E : Type*}

@[expose] noncomputable def join (c : ℝ) (f g : ℝ → E) (t : ℝ) : E :=
  if t ≤ c then f t else g t

theorem join_apply_left (c : ℝ) (f g : ℝ → E) {t : ℝ} (ht : t ≤ c) :
    join c f g t = f t := by
  simp only [join, ite_eq_left ht]

theorem join_apply_right (c : ℝ) (f g : ℝ → E) (hmatch : f c = g c)
    {t : ℝ} (ht : c ≤ t) : join c f g t = g t := by
  by_cases htc : t ≤ c
  · have heq : t = c := le_antisymm htc ht
    subst t
    simpa only [join, ite_eq_left le_rfl] using hmatch
  · simp only [join, ite_eq_right htc]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_join_at_cut (c : ℝ) (f g : ℝ → E) (p : E)
    (hf : HasDerivWithinAt f p (Iic c) c)
    (hg : HasDerivWithinAt g p (Ici c) c) (hmatch : f c = g c) :
    HasDerivAt (join c f g) p c := by
  have hleft : HasDerivWithinAt (join c f g) p (Iic c) c :=
    hf.congr_of_mem (fun t ht => join_apply_left c f g ht) le_rfl
  have hright : HasDerivWithinAt (join c f g) p (Ici c) c :=
    hg.congr_of_mem (fun t ht => join_apply_right c f g hmatch ht) le_rfl
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright

theorem joined_ode_on_negative_ray (c : ℝ) (hc : c < 0)
    (A : ℝ → E → E) (f g : ℝ → E)
    (hf : ∀ t ∈ Iic c, HasDerivWithinAt f (A t (f t)) (Iic c) t)
    (hg : ∀ t ∈ Icc c 0, HasDerivAt g (A t (g t)) t)
    (hmatch : f c = g c) :
    ∀ t < 0, HasDerivAt (join c f g) (A t (join c f g t)) t := by
  intro t ht
  rcases lt_trichotomy t c with htc | heq | hct
  · have hd := (hf t htc.le).hasDerivAt (Iic_mem_nhds htc)
    have he : join c f g =ᶠ[𝓝 t] f := by
      filter_upwards [Iio_mem_nhds htc] with s hs
      exact join_apply_left c f g hs.le
    rw [join_apply_left c f g htc.le]
    exact hd.congr_of_eventuallyEq he
  · subst t
    have hg' : HasDerivWithinAt g (A c (f c)) (Ici c) c := by
      rw [hmatch]
      exact (hg c ⟨le_rfl, hc.le⟩).hasDerivWithinAt
    have hd := hasDerivAt_join_at_cut c f g (A c (f c)) (hf c le_rfl) hg' hmatch
    simpa only [join_apply_left c f g le_rfl] using hd
  · have hd := hg t ⟨hct.le, ht.le⟩
    have he : join c f g =ᶠ[𝓝 t] g := by
      filter_upwards [Ioi_mem_nhds hct] with s hs
      exact join_apply_right c f g hmatch hs.le
    rw [join_apply_right c f g hmatch hct.le]
    exact hd.congr_of_eventuallyEq he

end GiantVortex.PrivateNegativeRayJoin

end
