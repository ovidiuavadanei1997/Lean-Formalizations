module

public import GiantVortex.HalfLineWeightedJetNorm

/-! Construction of the literal weighted jet from separate value and velocity bounds. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineC1

theorem exists_jet_of_bounds {a A B : ℝ} {w0 w1 : C(Ici a, ℝ)} {u v : ℝ → ℝ}
    (h0 : ∀ x, 0 < w0 x) (h1 : ∀ x, 0 < w1 x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ x ∈ Ici a, HasDerivWithinAt u (v x) (Ici a) x)
    (hv : ContinuousOn v (Ici a))
    (hb0 : ∀ x : Ici a, |u x| ≤ A * w0 x)
    (hb1 : ∀ x : Ici a, |v x| ≤ B * w1 x) :
    ∃ z : Jet a w0 w1, (∀ x, value z x = u x ∧ velocity z x = v x) ∧ ‖z‖ ≤ A + B := by
  have hc0 : Continuous (fun x : Ici a => u x / w0 x) :=
    (show ContinuousOn u (Ici a) from fun x hx => (hu x hx).continuousWithinAt).domRestrict.div
      w0.continuous (fun x => (h0 x).ne')
  have hn0 : ∀ x : Ici a, ‖u x / w0 x‖ ≤ A := fun x =>
    (Real.norm_eq_abs _).trans_le ((abs_div _ _).trans_le
      ((congrArg (fun t => |u x| / t) (abs_of_pos (h0 x))).trans_le
        ((div_le_iff₀ (h0 x)).mpr (hb0 x))))
  have hn1 : ∀ x : Ici a, ‖v x / w1 x‖ ≤ B := fun x =>
    (Real.norm_eq_abs _).trans_le ((abs_div _ _).trans_le
      ((congrArg (fun t => |v x| / t) (abs_of_pos (h1 x))).trans_le
        ((div_le_iff₀ (h1 x)).mpr (hb1 x))))
  let q : Pair a := WithLp.toLp 1
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hc0 A hn0,
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ici a => v x / w1 x)
        (hv.domRestrict.div w1.continuous (fun x => (h1 x).ne')) B hn1)
  have hq : ∀ x, w0 x * q.fst x = u x ∧ w1 x * q.snd x = v x :=
    fun x => ⟨mul_div_cancel₀ (u x) (h0 x).ne', mul_div_cancel₀ (v x) (h1 x).ne'⟩
  exact ⟨⟨q, u, fun x => (hq x).1.symm,
    fun x => (hu x x.property).congr_deriv (hq x).2.symm⟩, hq,
    (WithLp.prod_norm_eq_of_L1 q).trans_le (add_le_add
      ((BoundedContinuousFunction.norm_le hA).mpr hn0)
      ((BoundedContinuousFunction.norm_le hB).mpr hn1))⟩

end GiantVortex.HalfLineC1
end
