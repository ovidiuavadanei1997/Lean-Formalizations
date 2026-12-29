module

public import GiantVortex.PrivateScalarWronskian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Literal reduction of order and raw two-dimensional scalar bases on a closed ray. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PrivateLiteralScalarCompanion

@[expose] noncomputable def primitive (u : ℝ → ℝ) (c x0 x : ℝ) : ℝ :=
  ∫ s in x0..x, (u (min s c))⁻¹ ^ 2

@[expose] noncomputable def position (u : ℝ → ℝ) (c x0 x : ℝ) : ℝ :=
  u x * primitive u c x0 x

@[expose] noncomputable def velocity (u up : ℝ → ℝ) (c x0 x : ℝ) : ℝ :=
  up x * primitive u c x0 x + (u x)⁻¹

theorem primitive_hasDerivAt {c x0 : ℝ} (u : ℝ → ℝ)
    (huc : ContinuousOn u (Iic c)) (hpos : ∀ x ∈ Iic c, 0 < u x)
    {x : ℝ} (hx : x ≤ c) :
    HasDerivAt (primitive u c x0) ((u x)⁻¹ ^ 2) x := by
  have hc : Continuous (fun s => u (min s c)) :=
    huc.comp_continuous (continuous_id.min continuous_const) (fun s => min_le_right s c)
  have hf : Continuous (fun s => (u (min s c))⁻¹ ^ 2) :=
    (hc.inv₀ (fun s => (hpos _ (min_le_right s c)).ne')).pow 2
  change HasDerivAt (fun y : ℝ => ∫ s in x0..y, (u (min s c))⁻¹ ^ 2)
    ((u x)⁻¹ ^ 2) x
  have hd : HasDerivAt (fun y : ℝ => ∫ s in x0..y, (u (min s c))⁻¹ ^ 2)
      ((u (min x c))⁻¹ ^ 2) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable x0 x)
      (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt
  rw [min_eq_left hx] at hd
  exact hd

theorem primitive_eq_literal {c x0 x : ℝ} (u : ℝ → ℝ)
    (hx0 : x0 ≤ c) (hx : x ≤ c) :
    primitive u c x0 x = ∫ s in x0..x, (u s)⁻¹ ^ 2 := by
  apply intervalIntegral.integral_congr
  intro s hs
  change (u (min s c))⁻¹ ^ 2 = (u s)⁻¹ ^ 2
  rw [min_eq_left (hs.2.trans (max_le hx0 hx))]

theorem position_hasDerivWithinAt {c x0 : ℝ} (u up : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hpos : ∀ x ∈ Iic c, 0 < u x) {x : ℝ} (hx : x ≤ c) :
    HasDerivWithinAt (position u c x0) (velocity u up c x0 x) (Iic c) x := by
  have hd := (hu x hx).fun_mul
    (primitive_hasDerivAt (x0 := x0) u (HasDerivWithinAt.continuousOn hu) hpos hx).hasDerivWithinAt
  convert hd using 1
  · rfl
  · dsimp only [velocity]
    field_simp [(hpos x hx).ne']

theorem velocity_hasDerivWithinAt {c x0 : ℝ} (p u up : ℝ → ℝ)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hpos : ∀ x ∈ Iic c, 0 < u x) {x : ℝ} (hx : x ≤ c) :
    HasDerivWithinAt (velocity u up c x0)
      (p x * position u c x0 x) (Iic c) x := by
  have hd := ((hup x hx).fun_mul
    (primitive_hasDerivAt (x0 := x0) u (HasDerivWithinAt.continuousOn hu) hpos hx).hasDerivWithinAt).add
    ((hu x hx).inv (hpos x hx).ne')
  convert hd using 1
  · rfl
  · dsimp only [position]
    field_simp [(hpos x hx).ne']
    ring

theorem literal_wronskian_one {c x0 : ℝ} (u up : ℝ → ℝ)
    (hpos : ∀ x ∈ Iic c, 0 < u x) {x : ℝ} (hx : x ≤ c) :
    u x * velocity u up c x0 x - up x * position u c x0 x = 1 := by
  dsimp only [velocity, position]
  field_simp [(hpos x hx).ne']
  ring

theorem primitive_self (u : ℝ → ℝ) (c x0 : ℝ) : primitive u c x0 x0 = 0 :=
  intervalIntegral.integral_same

theorem position_self (u : ℝ → ℝ) (c x0 : ℝ) : position u c x0 x0 = 0 := by
  rw [position, primitive_self, mul_zero]

theorem velocity_self (u up : ℝ → ℝ) (c x0 : ℝ) :
    velocity u up c x0 x0 = (u x0)⁻¹ := by
  rw [velocity, primitive_self, mul_zero, zero_add]

theorem existsUnique_raw_basis_coefficients {c x0 : ℝ}
    (p u up w wp : ℝ → ℝ) (hx0 : x0 ≤ c)
    (hu : ∀ x ∈ Iic c, HasDerivWithinAt u (up x) (Iic c) x)
    (hup : ∀ x ∈ Iic c, HasDerivWithinAt up (p x * u x) (Iic c) x)
    (hw : ∀ x ∈ Iic c, HasDerivWithinAt w (wp x) (Iic c) x)
    (hwp : ∀ x ∈ Iic c, HasDerivWithinAt wp (p x * w x) (Iic c) x)
    (hpos : ∀ x ∈ Iic c, 0 < u x) :
    ∃! ab : ℝ × ℝ, ∀ x ∈ Iic c,
      w x = ab.1 * u x + ab.2 * position u c x0 x ∧
      wp x = ab.1 * up x + ab.2 * velocity u up c x0 x := by
  let a : ℝ := w x0 / u x0
  let b : ℝ := u x0 * wp x0 - up x0 * w x0
  have hW : ∀ x ∈ Iic c, u x * wp x - up x * w x = b := by
    intro x hx
    exact PrivateScalarWronskian.wronskian_eq_on_Iic p u up w wp hu hup hw hwp hx hx0
  have hquot : ∀ x ∈ Iic c,
      HasDerivWithinAt (fun t => w t / u t) (b * (u x)⁻¹ ^ 2) (Iic c) x := by
    intro x hx
    convert (hw x hx).fun_div (hu x hx) (hpos x hx).ne' using 1
    have h := hW x hx
    field_simp [(hpos x hx).ne']
    linarith only [h]
  have hconst : ∀ x ∈ Iic c,
      HasDerivWithinAt (fun t => w t / u t - b * primitive u c x0 t) 0 (Iic c) x := by
    intro x hx
    convert (hquot x hx).fun_sub
      ((primitive_hasDerivAt (x0 := x0) u (HasDerivWithinAt.continuousOn hu) hpos hx).hasDerivWithinAt.const_mul b)
      using 1
    ring
  have hq : ∀ x ∈ Iic c, w x / u x - b * primitive u c x0 x = a := by
    intro x hx
    have h := PrivateScalarRayLimits.eq_of_hasDerivWithinAt_zero_Iic _ hconst hx hx0
    simpa only [primitive_self, mul_zero, sub_zero] using h
  have hposition : ∀ x ∈ Iic c,
      w x = a * u x + b * position u c x0 x := by
    intro x hx
    have heq : w x / u x = a + b * primitive u c x0 x := by linarith only [hq x hx]
    rw [div_eq_iff (hpos x hx).ne'] at heq
    rw [heq, position]
    ring
  have hvelocity : ∀ x ∈ Iic c,
      wp x = a * up x + b * velocity u up c x0 x := by
    intro x hx
    apply mul_left_cancel₀ (hpos x hx).ne'
    calc
      u x * wp x = b + up x * w x := by linarith only [hW x hx]
      _ = u x * (a * up x + b * velocity u up c x0 x) := by
        rw [hposition x hx]
        dsimp only [position, velocity]
        field_simp [(hpos x hx).ne']
        ring
  refine ⟨(a, b), fun x hx => ⟨hposition x hx, hvelocity x hx⟩, ?_⟩
  intro ab hab
  have hfirst := (hab x0 hx0).1
  rw [position_self, mul_zero, add_zero] at hfirst
  have ha : ab.1 = a := by
    apply (mul_right_cancel₀ (hpos x0 hx0).ne')
    change ab.1 * u x0 = (w x0 / u x0) * u x0
    rw [← hfirst, div_mul_cancel₀ _ (hpos x0 hx0).ne']
  have hsecond := (hab x0 hx0).2
  rw [velocity_self, ha] at hsecond
  have hb : ab.2 = b := by
    have hv := hvelocity x0 hx0
    rw [velocity_self] at hv
    have heq : ab.2 * (u x0)⁻¹ = b * (u x0)⁻¹ := by linarith only [hsecond, hv]
    exact mul_right_cancel₀ (inv_ne_zero (hpos x0 hx0).ne') heq
  exact Prod.ext ha hb

end GiantVortex.PrivateLiteralScalarCompanion

end
