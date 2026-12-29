module

public import GiantVortex.RightComparisonData
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Exact symmetric differences for the polynomial sources of Lemma 8.5.
The odd part along any line is linear plus a cubic independent of the base point. -/

noncomputable section
public section
open Set GiantVortex.PairedHalfLineC2
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)} {ρ : ℝ}
    {S : ExteriorC2Space β K → Forcing K}

private theorem odd_G (w g h a c t : ℝ) :
    let F := fun G H : ℝ => w * (-4 * G * H + 2 * G * H ^ 2)
    F (g + t * a) (h + t * c) - F (g - t * a) (h - t * c) =
      t * (F (g + a) (h + c) - F (g - a) (h - c) - (F a c - F (-a) (-c))) +
        t ^ 3 * (F a c - F (-a) (-c)) := by
  ring

private theorem odd_H (w b g h a c t : ℝ) :
    let F := fun G H : ℝ => w * (-(G ^ 2 - G ^ 2 * H + 3 * b * H ^ 2 - b * H ^ 3))
    F (g + t * a) (h + t * c) - F (g - t * a) (h - t * c) =
      t * (F (g + a) (h + c) - F (g - a) (h - c) - (F a c - F (-a) (-c))) +
        t ^ 3 * (F a c - F (-a) (-c)) := by
  ring

private theorem fields_linear (β : Ioo (0 : ℝ) 4) (y : Ici (K : ℝ)) :
    ∃ G H : ExteriorC2Space β K →L[ℝ] ℝ,
      (∀ u, fieldG u 0 y = G u) ∧ (∀ u, fieldH u 0 y = H u) :=
  let w := expWeight K (Real.sqrt 2)
  let v := expWeight K (Real.sqrt (2 * (β : ℝ)))
  let L := (jetSubmodule K w v).subtypeL
  let e := BoundedContinuousFunction.evalCLM ℝ (β := ℝ) y
  ⟨w y • e.comp ((projectG K 0).comp L), v y • e.comp ((projectH K 0).comp L),
    fun _ => rfl, fun _ => rfl⟩

private theorem scaled_odd (hs : scaled ρ S) (u x : ExteriorC2Space β K) (t : ℝ) :
    S (u + t • x) - S (u - t • x) =
      t • (S (u + x) - S (u - x) - (S x - S (-x))) + t ^ 3 • (S x - S (-x)) :=
  Prod.ext
    (BoundedContinuousFunction.ext fun y =>
      let ⟨G, H, hg, hh⟩ := fields_linear β y
      by simpa only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
        BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply,
        BoundedContinuousFunction.smul_apply, fun z => (hs z y).1, hg, hh,
        map_sub, map_add, map_neg, map_smul, smul_eq_mul] using
          odd_G (Real.exp ((Real.sqrt 2 + ρ) * (y : ℝ))) (G u) (H u) (G x) (H x) t)
    (BoundedContinuousFunction.ext fun y =>
      let ⟨G, H, hg, hh⟩ := fields_linear β y
      by simpa only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
        BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply,
        BoundedContinuousFunction.smul_apply, fun z => (hs z y).2, hg, hh,
        map_sub, map_add, map_neg, map_smul, smul_eq_mul] using
          odd_H (Real.exp ((Real.sqrt (2 * (β : ℝ)) + ρ) * (y : ℝ))) β (G u) (H u) (G x) (H x) t)

private theorem source_line (hS : ContDiff ℝ 2 S) (u x : ExteriorC2Space β K) :
    HasDerivAt (fun t : ℝ => S (u + t • x)) (d1 S u x) 0 :=
  (hS.differentiable (by decide) u).hasFDerivAt.hasLineDerivAt x

private theorem cubic_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F) :
    HasDerivAt (fun t : ℝ => t • a + t ^ 3 • b) a 0 :=
  let h := hasDerivAt_id' (0 : ℝ)
  have hc : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 := by
    simpa only [show (3 : ℕ) - 1 = 2 from rfl, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul] using h.fun_pow 3
  by simpa only [one_smul, zero_smul, add_zero] using
    (h.smul_const a).fun_add (hc.smul_const b)

/-- Removing the pure cubic term gives the exact first variation. -/
private theorem central_d1 (hS : ContDiff ℝ 2 S) (hs : scaled ρ S) (u x : ExteriorC2Space β K) :
    d1 S u x = (1/2 : ℝ) • (S (u + x) - S (u - x) - (S x - S (-x))) :=
  let b := S x - S (-x)
  let a := S (u + x) - S (u - x) - b
  have h : HasDerivAt (fun t : ℝ => t • a + t ^ 3 • b)
      (d1 S u x - -d1 S u x) 0 := by
    simpa only [a, b, smul_neg, ← sub_eq_add_neg, scaled_odd hs, d1, map_neg] using
      (source_line hS u x).fun_sub (source_line hS u (-x))
  calc
    d1 S u x = (1/2 : ℝ) • (d1 S u x - -d1 S u x) := by module
    _ = _ := congrArg ((1/2 : ℝ) • ·) (h.unique (cubic_line a b))

/-- The two step sizes cancel the pure cubic term. -/
theorem scaled_d1 (hS : ContDiff ℝ 2 S) (hs : scaled ρ S) (u x : ExteriorC2Space β K) :
    d1 S u x = (2/3 : ℝ) • (S (u + x) - S (u - x)) -
      (1/12 : ℝ) • (S (u + (2 : ℝ) • x) - S (u - (2 : ℝ) • x)) := by
  rw [central_d1 hS hs, scaled_odd hs]
  module

private theorem central_d2 (hS : ContDiff ℝ 2 S) (hs : scaled ρ S)
    (u x y : ExteriorC2Space β K) :
    d2 S u x y = (1/2 : ℝ) • (d1 S (u + x) y - d1 S (u - x) y) :=
  have hd : ContDiff ℝ 1 (fun t => d1 S t x) :=
    (hS.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have h : HasDerivAt (fun t : ℝ => d1 S (u + t • y) x) (d2 S u x y) 0 :=
    (hd.differentiable_one u).hasFDerivAt.hasLineDerivAt y
  let k := (source_line hS (u + x) y).fun_sub (source_line hS (u - x) y)
  have hv : HasDerivAt (fun t : ℝ => (1/2 : ℝ) •
      (S (u + x + t • y) - S (u - x + t • y) - (S x - S (-x))))
      ((1/2 : ℝ) • (d1 S (u + x) y - d1 S (u - x) y)) 0 :=
    (k.sub_const (S x - S (-x))).const_smul (1/2 : ℝ)
  h.unique (by simpa only [central_d1 hS hs, add_right_comm u x, sub_add_eq_add_sub] using hv)

/-- The remaining quadratic in the base point has an exact centered derivative. -/
theorem scaled_d2 (hS : ContDiff ℝ 2 S) (hs : scaled ρ S) (u x y : ExteriorC2Space β K) :
    d2 S u x y = (1/2 : ℝ) • (d1 S (u + y) x - d1 S (u - y) x) := by
  simp only [central_d2 hS hs, central_d1 hS hs, add_right_comm u x y, sub_right_comm u x y,
    sub_add_eq_add_sub]
  module

end GiantVortex.RightTail
end
