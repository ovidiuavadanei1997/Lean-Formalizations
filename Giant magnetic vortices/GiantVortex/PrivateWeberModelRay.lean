module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# The exact closed negative Weber ray and its minus-infinity filter

These helpers concern the literal subtype `Iic (-κ)` and the literal ambient
filter pullback `comap Subtype.val atBot`. No function is assumed bounded, no
weighted function space is introduced, and no Weber state is selected.
-/

public section

open Filter Set

namespace GiantVortex.PrivateWeberModelRay

theorem ray_point_le_neg_one {κ : ℝ} (hκ : 1 ≤ κ) (x : Iic (-κ)) :
    (x : ℝ) ≤ -1 :=
  x.property.trans (neg_le_neg hκ)

theorem ray_point_neg {κ : ℝ} (hκ : 1 ≤ κ) (x : Iic (-κ)) :
    (x : ℝ) < 0 :=
  lt_of_le_of_lt (ray_point_le_neg_one hκ x) (by norm_num)

theorem ray_point_ne_zero {κ : ℝ} (hκ : 1 ≤ κ) (x : Iic (-κ)) :
    (x : ℝ) ≠ 0 :=
  (ray_point_neg hκ x).ne

theorem ray_point_abs_ge_cutoff {κ : ℝ} (hκ : 1 ≤ κ) (x : Iic (-κ)) :
    κ ≤ |(x : ℝ)| := by
  rw [abs_of_neg (ray_point_neg hκ x)]
  simpa only [neg_neg] using neg_le_neg x.property

theorem ray_nonempty (κ : ℝ) : (Iic (-κ)).Nonempty :=
  nonempty_Iic

/-- An explicit point of the same ray lies below every prescribed real number. -/
theorem ray_exists_lt (κ r : ℝ) : ∃ x : Iic (-κ), (x : ℝ) < r := by
  refine ⟨⟨min (r - 1) (-κ), min_le_right _ _⟩, ?_⟩
  exact lt_of_le_of_lt (min_le_left _ _) (sub_lt_self r zero_lt_one)

theorem ray_not_bddBelow (κ : ℝ) : ¬ BddBelow (Iic (-κ)) := by
  apply not_bddBelow_iff.2
  intro r
  obtain ⟨x, hxr⟩ := ray_exists_lt κ r
  exact ⟨(x : ℝ), x.property, hxr⟩

/-- The public goal's pullback is the ordinary order filter on the exact ray. -/
theorem ray_comap_atBot_eq (κ : ℝ) :
    comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ) =
      (atBot : Filter (Iic (-κ))) :=
  (Filter.atBot_Iic_eq (-κ)).symm

theorem ray_map_atBot_eq (κ : ℝ) :
    map (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter (Iic (-κ))) =
      (atBot : Filter ℝ) :=
  Filter.map_val_Iic_atBot (-κ)

/-- The normalized ray filter has the full ambient minus-infinity image. -/
theorem ray_map_comap_atBot_eq (κ : ℝ) :
    map (fun x : Iic (-κ) => (x : ℝ))
      (comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ)) =
        (atBot : Filter ℝ) := by
  rw [ray_comap_atBot_eq]
  exact ray_map_atBot_eq κ

theorem ray_comap_atBot_neBot (κ : ℝ) :
    NeBot (comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ)) := by
  rw [ray_comap_atBot_eq]
  infer_instance

theorem ray_val_tendsto_atBot (κ : ℝ) :
    Tendsto (fun x : Iic (-κ) => (x : ℝ))
      (comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ))
      (atBot : Filter ℝ) :=
  (ray_map_comap_atBot_eq κ).le

/-- This changes only the equal source filters of an arbitrary raw function. -/
theorem ray_tendsto_iff {β : Type*} (κ : ℝ) (f : Iic (-κ) → β) (l : Filter β) :
    Tendsto f
      (comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ)) l ↔
        Tendsto f (atBot : Filter (Iic (-κ))) l := by
  rw [ray_comap_atBot_eq]

/-- Closed-ray facts on the exact positive carrier and fixed literal cutoff of
the public model goal; there is no further hypothesis about a raw state. -/
theorem model_ray_facts (ν : Set.Ioi (0 : ℝ)) :
    let a : ℝ := ((ν : ℝ) - 1) / 2
    let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
    let T : Set ℝ := Set.Iic (-κ)
    (∀ x : T, (x : ℝ) ≤ -1 ∧ (x : ℝ) < 0 ∧ (x : ℝ) ≠ 0 ∧ κ ≤ |(x : ℝ)|) ∧
      T.Nonempty ∧
      (¬ BddBelow T) ∧
      (∀ r : ℝ, ∃ x : T, (x : ℝ) < r) ∧
      comap (fun x : T => (x : ℝ)) (atBot : Filter ℝ) = (atBot : Filter T) ∧
      NeBot (comap (fun x : T => (x : ℝ)) (atBot : Filter ℝ)) ∧
      map (fun x : T => (x : ℝ))
        (comap (fun x : T => (x : ℝ)) (atBot : Filter ℝ)) = (atBot : Filter ℝ) ∧
      Tendsto (fun x : T => (x : ℝ))
        (comap (fun x : T => (x : ℝ)) (atBot : Filter ℝ)) (atBot : Filter ℝ) := by
  let a : ℝ := ((ν : ℝ) - 1) / 2
  let κ : ℝ := 1 + Real.sqrt (2 * (ν : ℝ)) + 2 * Real.sqrt |a * (a - 1)|
  have hκ : 1 ≤ κ := by
    dsimp only [κ]
    linarith only [Real.sqrt_nonneg (2 * (ν : ℝ)),
      Real.sqrt_nonneg |a * (a - 1)|]
  change
    (∀ x : Iic (-κ),
      (x : ℝ) ≤ -1 ∧ (x : ℝ) < 0 ∧ (x : ℝ) ≠ 0 ∧ κ ≤ |(x : ℝ)|) ∧
      (Iic (-κ)).Nonempty ∧
      (¬ BddBelow (Iic (-κ))) ∧
      (∀ r : ℝ, ∃ x : Iic (-κ), (x : ℝ) < r) ∧
      comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ) =
        (atBot : Filter (Iic (-κ))) ∧
      NeBot (comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ)) ∧
      map (fun x : Iic (-κ) => (x : ℝ))
        (comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ)) =
          (atBot : Filter ℝ) ∧
      Tendsto (fun x : Iic (-κ) => (x : ℝ))
        (comap (fun x : Iic (-κ) => (x : ℝ)) (atBot : Filter ℝ)) (atBot : Filter ℝ)
  refine ⟨?_, ray_nonempty κ, ray_not_bddBelow κ, ray_exists_lt κ,
    ray_comap_atBot_eq κ, ray_comap_atBot_neBot κ, ray_map_comap_atBot_eq κ,
    ray_val_tendsto_atBot κ⟩
  intro x
  exact ⟨ray_point_le_neg_one hκ x, ray_point_neg hκ x,
    ray_point_ne_zero hκ x, ray_point_abs_ge_cutoff hκ x⟩

end GiantVortex.PrivateWeberModelRay

end
