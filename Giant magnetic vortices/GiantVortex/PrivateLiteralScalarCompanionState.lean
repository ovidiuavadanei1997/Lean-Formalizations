module

public import GiantVortex.PrivateLiteralScalarCompanion

/-! Continuous two-dimensional states for literal reduction of order on a closed ray. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateLiteralScalarCompanion

theorem exists_literal_companion_state_basis {c : ℝ} (p : ℝ → ℝ)
    (U : C(Iic c, ℝ × ℝ))
    (hU : ∀ x : Iic c,
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t c, min_le_right t c⟩).1)
        (U x).2 (Iic c) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (U ⟨min t c, min_le_right t c⟩).2)
        (p x * (U x).1) (Iic c) (x : ℝ))
    (hpos : ∀ x : Iic c, 0 < (U x).1) :
    ∀ x0 : Iic c, ∃ V : C(Iic c, ℝ × ℝ),
      (∀ x : Iic c,
        HasDerivWithinAt
          (fun t : ℝ => (V ⟨min t c, min_le_right t c⟩).1)
          (V x).2 (Iic c) (x : ℝ) ∧
        HasDerivWithinAt
          (fun t : ℝ => (V ⟨min t c, min_le_right t c⟩).2)
          (p x * (V x).1) (Iic c) (x : ℝ)) ∧
      (∀ x : Iic c,
        (V x).1 = (U x).1 * ∫ s in (x0 : ℝ)..(x : ℝ),
          ((U ⟨min s c, min_le_right s c⟩).1)⁻¹ ^ 2) ∧
      (∀ x : Iic c,
        (V x).2 = (U x).2 * (∫ s in (x0 : ℝ)..(x : ℝ),
          ((U ⟨min s c, min_le_right s c⟩).1)⁻¹ ^ 2) + ((U x).1)⁻¹) ∧
      (∀ x : Iic c, (U x).1 * (V x).2 - (U x).2 * (V x).1 = 1) ∧
      (∀ W : C(Iic c, ℝ × ℝ),
        (∀ x : Iic c,
          HasDerivWithinAt
            (fun t : ℝ => (W ⟨min t c, min_le_right t c⟩).1)
            (W x).2 (Iic c) (x : ℝ) ∧
          HasDerivWithinAt
            (fun t : ℝ => (W ⟨min t c, min_le_right t c⟩).2)
            (p x * (W x).1) (Iic c) (x : ℝ)) →
        ∃! ab : ℝ × ℝ, W = ab.1 • U + ab.2 • V) := by
  intro x0
  let u : ℝ → ℝ := fun t => (U ⟨min t c, min_le_right t c⟩).1
  let up : ℝ → ℝ := fun t => (U ⟨min t c, min_le_right t c⟩).2
  have hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x := by
    intro x hx
    simpa only [u, up, min_eq_left hx] using (hU ⟨x, hx⟩).1
  have hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x := by
    intro x hx
    simpa only [u, up, min_eq_left hx] using (hU ⟨x, hx⟩).2
  have hupos : ∀ x ∈ Iic c, 0 < u x := by
    intro x hx
    exact hpos _
  have hv : ∀ x ∈ Iic c,
      HasDerivWithinAt (position u c x0) (velocity u up c x0 x) (Iic c) x :=
    fun x hx => position_hasDerivWithinAt u up hu hupos hx
  have hvp : ∀ x ∈ Iic c,
      HasDerivWithinAt (velocity u up c x0) (p x * position u c x0 x) (Iic c) x :=
    fun x hx => velocity_hasDerivWithinAt p u up hu hup hupos hx
  let V : C(Iic c, ℝ × ℝ) :=
    ⟨fun x => (position u c x0 x, velocity u up c x0 x),
      (continuousOn_iff_continuous_domRestrict.mp (HasDerivWithinAt.continuousOn hv)).prodMk
        (continuousOn_iff_continuous_domRestrict.mp (HasDerivWithinAt.continuousOn hvp))⟩
  have hVfirst (x : Iic c) : (V x).1 = position u c x0 x := rfl
  have hVsecond (x : Iic c) : (V x).2 = velocity u up c x0 x := rfl
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · apply (hv x x.property).congr
      · intro t ht
        change position u c x0 (min t c) = position u c x0 t
        rw [min_eq_left ht]
      · change position u c x0 (min (x : ℝ) c) = position u c x0 x
        rw [min_eq_left x.property]
    · apply (hvp x x.property).congr
      · intro t ht
        change velocity u up c x0 (min t c) = velocity u up c x0 t
        rw [min_eq_left ht]
      · change velocity u up c x0 (min (x : ℝ) c) = velocity u up c x0 x
        rw [min_eq_left x.property]
  · intro x
    change u x * primitive u c x0 x = (U x).1 * ∫ s in (x0 : ℝ)..(x : ℝ), (u s)⁻¹ ^ 2
    rw [primitive_eq_literal u x0.property x.property]
    simp only [u, min_eq_left x.property]
  · intro x
    change up x * primitive u c x0 x + (u x)⁻¹ =
      (U x).2 * (∫ s in (x0 : ℝ)..(x : ℝ), (u s)⁻¹ ^ 2) + ((U x).1)⁻¹
    rw [primitive_eq_literal u x0.property x.property]
    simp only [u, up, min_eq_left x.property]
  · intro x
    have h := literal_wronskian_one (x0 := (x0 : ℝ)) u up hupos x.property
    simpa only [hVfirst, hVsecond, u, up, min_eq_left x.property] using h
  · intro W hW
    let w : ℝ → ℝ := fun t => (W ⟨min t c, min_le_right t c⟩).1
    let wp : ℝ → ℝ := fun t => (W ⟨min t c, min_le_right t c⟩).2
    have hw : ∀ x ∈ Iic c, HasDerivWithinAt w (wp x) (Iic c) x := by
      intro x hx
      simpa only [w, wp, min_eq_left hx] using (hW ⟨x, hx⟩).1
    have hwp : ∀ x ∈ Iic c, HasDerivWithinAt wp (p x * w x) (Iic c) x := by
      intro x hx
      simpa only [w, wp, min_eq_left hx] using (hW ⟨x, hx⟩).2
    obtain ⟨ab, hab, huniq⟩ := existsUnique_raw_basis_coefficients p u up w wp
      x0.property hu hup hw hwp hupos
    refine ⟨ab, ?_, ?_⟩
    · apply ContinuousMap.ext
      intro x
      apply Prod.ext
      · simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hVfirst, hVsecond, w, u, min_eq_left x.property] using (hab x x.property).1
      · simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hVfirst, hVsecond, wp, up, min_eq_left x.property] using (hab x x.property).2
    · intro cd hcd
      apply huniq cd
      intro x hx
      have heq := congrArg (fun F : C(Iic c, ℝ × ℝ) => F ⟨x, hx⟩) hcd
      constructor
      · have h := congrArg Prod.fst heq
        simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hVfirst, hVsecond, w, u, min_eq_left hx] using h
      · have h := congrArg Prod.snd heq
        simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hVfirst, hVsecond, wp, up, min_eq_left hx] using h

end GiantVortex.PrivateLiteralScalarCompanion

end
