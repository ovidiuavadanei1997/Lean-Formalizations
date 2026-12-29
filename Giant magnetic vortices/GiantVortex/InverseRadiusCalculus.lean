module

public import GiantVortex.InverseRadiusGeometry
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar Liouville transform at a finite regular-singular endpoint. -/

public section
open Set
namespace GiantVortex.InverseRadius

@[expose] noncomputable def value (f : ℝ → ℝ) (x : ℝ) : ℝ := -x * f (coordinate x)

@[expose] noncomputable def firstJet (f fp : ℝ → ℝ) (x : ℝ) : ℝ :=
  coordinate x * fp (coordinate x) - f (coordinate x)

theorem value_hasDerivWithinAt {L x : ℝ} {f : ℝ → ℝ} {v : ℝ}
    (hL : 0 < L) (hx : x ∈ Iic (-L⁻¹))
    (hf : HasDerivWithinAt f v (Ioc 0 L) (coordinate x)) :
    HasDerivWithinAt (value f) (coordinate x * v - f (coordinate x)) (Iic (-L⁻¹)) x := by
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos (inv_pos.mpr hL))
  have hc := hf.comp x (coordinate_hasDerivAt hxneg.ne).hasDerivWithinAt
    (coordinate_mapsTo hL)
  have hd := ((hasDerivAt_id x).neg.hasDerivWithinAt).mul hc
  convert hd using 1
  · rfl
  · simp only [Function.comp_apply, Pi.neg_apply, id_eq, coordinate]
    field_simp [hxneg.ne]
    ring

theorem firstJet_hasDerivWithinAt {L x : ℝ} {f fp : ℝ → ℝ} {w : ℝ}
    (hL : 0 < L) (hx : x ∈ Iic (-L⁻¹))
    (hf : HasDerivWithinAt f (fp (coordinate x)) (Ioc 0 L) (coordinate x))
    (hfp : HasDerivWithinAt fp w (Ioc 0 L) (coordinate x)) :
    HasDerivWithinAt (firstJet f fp) ((coordinate x) ^ 3 * w) (Iic (-L⁻¹)) x := by
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos (inv_pos.mpr hL))
  have hc := (coordinate_hasDerivAt hxneg.ne).hasDerivWithinAt (s := Iic (-L⁻¹))
  have hd := (hc.mul (hfp.comp x hc (coordinate_mapsTo hL))).sub
    (hf.comp x hc (coordinate_mapsTo hL))
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply]
    ring

theorem firstJet_equation {L x : ℝ} {f fp V : ℝ → ℝ}
    (hL : 0 < L) (hx : x ∈ Iic (-L⁻¹))
    (hf : HasDerivWithinAt f (fp (coordinate x)) (Ioc 0 L) (coordinate x))
    (hfp : HasDerivWithinAt fp (V (coordinate x) * f (coordinate x))
      (Ioc 0 L) (coordinate x)) :
    HasDerivWithinAt (firstJet f fp)
      ((coordinate x) ^ 4 * V (coordinate x) * value f x) (Iic (-L⁻¹)) x := by
  convert firstJet_hasDerivWithinAt hL hx hf hfp using 1
  dsimp only [coordinate, value]
  have hxneg : x < 0 := hx.trans_lt (neg_neg_of_pos (inv_pos.mpr hL))
  field_simp [hxneg.ne]

end GiantVortex.InverseRadius
end
