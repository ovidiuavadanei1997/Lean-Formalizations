module

public import GiantVortex.PairedHalfLineC2Basic

/-! The exact sum of paired suprema and pointwise bounds for weighted second jets. -/

noncomputable section
public section
open Set
namespace GiantVortex.PairedHalfLineC2

/-- The sum and supremum occur in precisely this order. -/
theorem norm_eq {a : ℝ} {wG wH : C(Ici a, ℝ)} (z : Jet a wG wH) :
    ‖z‖ = ∑ j : Fin 3, ⨆ x : Ici a, (|(z.val j x).fst| + |(z.val j x).snd|) := by
  change ‖z.val‖ = _
  simp_rw [PiLp.norm_eq_of_L1, BoundedContinuousFunction.norm_eq_iSup_norm,
    WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs]

theorem fieldG_div_weight {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) (x : Ici a) (h : wG x ≠ 0) :
    fieldG z j x / wG x = (z.val j x).fst :=
  mul_div_cancel_left₀ (z.val j x).fst h

theorem fieldH_div_weight {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) (x : Ici a) (h : wH x ≠ 0) :
    fieldH z j x / wH x = (z.val j x).snd :=
  mul_div_cancel_left₀ (z.val j x).snd h

theorem norm_eq_quotients {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (hG : ∀ x, wG x ≠ 0) (hH : ∀ x, wH x ≠ 0) :
    ‖z‖ = ∑ j : Fin 3, ⨆ x : Ici a,
      (|fieldG z j x / wG x| + |fieldH z j x / wH x|) := by
  simp_rw [fieldG_div_weight z _ _ (hG _), fieldH_div_weight z _ _ (hH _)]
  exact norm_eq z

theorem pointwise_pair_le_norm {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (j : Fin 3) (x : Ici a) :
    |(z.val j x).fst| + |(z.val j x).snd| ≤ ‖z‖ := by
  change |(z.val j x).fst| + |(z.val j x).snd| ≤ ‖z.val‖
  simpa only [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs] using
    ((z.val j).norm_coe_le_norm x).trans (PiLp.norm_apply_le z.val j)

theorem norm_le_of_pair_bounds {a : ℝ} {wG wH : C(Ici a, ℝ)}
    (z : Jet a wG wH) (B : Fin 3 → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ j x, |(z.val j x).fst| + |(z.val j x).snd| ≤ B j) :
    ‖z‖ ≤ ∑ j : Fin 3, B j := by
  change ‖z.val‖ ≤ _
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum (fun j _ => (BoundedContinuousFunction.norm_le (hB j)).mpr
    (fun x => by simpa only [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs] using hb j x))

end GiantVortex.PairedHalfLineC2
end
