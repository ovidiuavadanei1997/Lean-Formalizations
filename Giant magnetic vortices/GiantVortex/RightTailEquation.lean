module

public import GiantVortex.RightTailResponseLinear

/-! Literal forward equations with the homogeneous terms on the left. -/

noncomputable section
public section
open Set MeasureTheory GiantVortex.PairedHalfLineC2
open scoped BoundedContinuousFunction
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

@[expose] def source (u : ExteriorC2Space β K) (t : ℝ) : ℝ × ℝ :=
  let G := HalfLineC1.extend (fieldG u 0) t
  let H := HalfLineC1.extend (fieldH u 0) t
  (-4 * G * H + 2 * G * H ^ 2, -(G ^ 2 - G ^ 2 * H + 3 * (β : ℝ) * H ^ 2 - (β : ℝ) * H ^ 3))

/-- The actual map from u to v, including absolute convergence on each ray. -/
@[expose] def volterra (r : Option ℝ) (a : ℝ × ℝ) (u v : ExteriorC2Space β K) : Prop :=
  ∀ y : Ici (K : ℝ),
    row (kernel r (Real.sqrt 2) 1 y) (fun t => (source u t).1) y
      (fieldG v 0 y - a.1 * mode r (Real.sqrt 2) 1 y) ∧
    row (kernel r (Real.sqrt (2 * (β : ℝ))) 0 y) (fun t => (source u t).2) y
      (fieldH v 0 y - a.2 * mode r (Real.sqrt (2 * (β : ℝ))) 0 y)

theorem volterra_unique {r : Option ℝ} {a : ℝ × ℝ} {u v w : ExteriorC2Space β K}
    (hv : volterra r a u v) (hw : volterra r a u w) : v = w :=
  exteriorC2Space_ext
    (fun y => sub_left_inj.mp ((hv y).1.2.trans (hw y).1.2.symm))
    (fun y => sub_left_inj.mp ((hv y).2.2.trans (hw y).2.2.symm))

theorem row_of_scaled {u : Ici (K : ℝ) →ᵇ ℝ} {x : Ici (K : ℝ)} {a v : ℝ}
    {k F : ℝ → ℝ} (h : row k (force K a u) x v)
    (hu : ∀ t : Ici (K : ℝ), u t = Real.exp (a * (t : ℝ)) * F t) :
    row k F x v := by
  have he : EqOn (fun t => k t * force K a u t) (fun t => k t * F t) (Ici (x : ℝ)) := by
    intro t ht
    have hKt : (K : ℝ) ≤ t := x.property.trans ht
    have hut : u ⟨max (K : ℝ) t, le_max_left _ _⟩ = Real.exp (a * t) * F t :=
      (congrArg u (Subtype.ext (max_eq_right hKt) :
        (⟨max (K : ℝ) t, le_max_left _ _⟩ : Ici (K : ℝ)) = ⟨t,hKt⟩)).trans (hu ⟨t,hKt⟩)
    simp only [force, hut, neg_mul, mul_right_comm (Real.exp (a*t)) (F t),
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact ⟨h.1.congr_fun he measurableSet_Ici, h.2.trans (setIntegral_congr_fun measurableSet_Ici he)⟩

theorem volterra_of_rows {r : Option ℝ} {a : ℝ × ℝ} {u l v : ExteriorC2Space β K}
    (hl : ∀ y : Ici (K : ℝ), fieldG l 0 y = a.1 * mode r (Real.sqrt 2) 1 y ∧
      fieldH l 0 y = a.2 * mode r (Real.sqrt (2 * (β : ℝ))) 0 y)
    (hv : ∀ y : Ici (K : ℝ),
      row (kernel r (Real.sqrt 2) 1 y) (fun t => (source u t).1) y (fieldG v 0 y) ∧
      row (kernel r (Real.sqrt (2 * (β : ℝ))) 0 y) (fun t => (source u t).2) y (fieldH v 0 y)) :
    volterra r a u (l + v) := by
  intro y
  rw [(exterior_fields_add l v 0 y).1, (exterior_fields_add l v 0 y).2,
    (hl y).1, (hl y).2, add_sub_cancel_left, add_sub_cancel_left]
  exact hv y

end GiantVortex.RightTail
end
