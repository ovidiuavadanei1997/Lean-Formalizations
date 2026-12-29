module

public import GiantVortex.RightTangentData
import GiantVortex.PairedHalfLineC2Construction
import GiantVortex.RightTailCanonicalCoefficients
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Choose

/-! The canonical planar pair on a closed right ray. The additive asymptotics
bound its three weighted derivative orders uniformly in the cutoff. -/

public section
open Set GiantVortex.PairedHalfLineC2
open scoped ContDiff
namespace GiantVortex.RightTail
open RightTailCanonicalInput

private theorem weighted_jet_of_remainder {f : ℝ → ℝ} {a p κ C y : ℝ} {j : ℕ}
    (hf : ContDiff ℝ ∞ f) (hκ : 0 < κ) (hC : 0 < C) (hy : 1 ≤ y)
    (hr : |iteratedDeriv j (fun t => f t - a * Real.exp (-p * t)) y| ≤
      C * Real.exp (-(p + κ) * y)) :
    |iteratedDeriv j f y / Real.exp (-p * y)| ≤ C + |a * (-p) ^ j| := by
  have he : ContDiff ℝ ∞ (fun t : ℝ => a * Real.exp (-p * t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  rw [iteratedDeriv_fun_sub ((contDiff_infty.mp hf j).contDiffAt)
    ((contDiff_infty.mp he j).contDiffAt), iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_const_mul, ← mul_assoc] at hr
  have hdecay : Real.exp (-(p + κ) * y) ≤ Real.exp (-p * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_add_of_nonneg_right hκ.le)) (zero_le_one.trans hy))
  rw [abs_div, Real.abs_exp, div_le_iff₀ (Real.exp_pos _), add_mul]
  have ht := abs_sub_abs_le_abs_sub (iteratedDeriv j f y) (a * (-p) ^ j * Real.exp (-p * y))
  refine (sub_le_iff_le_add.mp ht).trans (add_le_add
    (hr.trans (mul_le_mul_of_nonneg_left hdecay hC.le)) ?_)
  rw [abs_mul, Real.abs_exp]

private theorem uniform_interface_order (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (j : Fin 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ∈ J, ∀ y : ℝ, 1 ≤ y →
      |iteratedDeriv j.val (interfaceOrbit β).2 y / Real.exp (-Real.sqrt 2 * y)| +
      |iteratedDeriv j.val (eta β) y / Real.exp (-Real.sqrt (2 * (β : ℝ)) * y)| ≤ B := by
  obtain ⟨G, H, _, hG, hH, _, hjets⟩ :=
    RightTailCanonicalCoefficients.exists_global_positive_continuous_coefficients_and_additive_jets
  obtain ⟨κ, hκ, hrem⟩ := hjets J hJ.closure
  obtain ⟨C, hC, hr⟩ := hrem j.val
  have hc : Continuous (fun β : Ioo (0 : ℝ) 4 =>
      |G β * (-Real.sqrt 2) ^ j.val| + |H β * (-Real.sqrt (2 * (β : ℝ))) ^ j.val|) :=
    (hG.mul continuous_const).abs.add
      (hH.mul ((Real.continuous_sqrt.comp (continuous_const.mul continuous_subtype_val)).neg.pow
        j.val)).abs
  obtain ⟨M, hM⟩ := hJ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C + C + |M|, add_pos_of_pos_of_nonneg (add_pos hC hC) (abs_nonneg _), ?_⟩
  intro β hβ y hy
  obtain ⟨hsH, hsG⟩ := scalar_profiles_contDiff β
  obtain ⟨hg, hh⟩ := hr β hβ y hy
  refine (add_le_add (weighted_jet_of_remainder hsG hκ hC hy hg)
    (weighted_jet_of_remainder hsH hκ hC hy hh)).trans ?_
  rw [add_add_add_comm]
  exact add_le_add le_rfl ((le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans ((hM β hβ).trans (le_abs_self M))))

private theorem jet_deriv_within {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ)
    (j : Fin 2) (x : ℝ) (_hx : x ∈ Ici a) :
    HasDerivWithinAt (iteratedDeriv j.castSucc.val f) (iteratedDeriv j.succ.val f x) (Ici a) x := by
  rw [Fin.val_succ, iteratedDeriv_succ]
  have hd := (contDiff_infty.mp hf (j.val + 1)).differentiable_iteratedDeriv' j.val x
  exact hd.hasDerivAt.hasDerivWithinAt

/-- One bound on a compact coupling set puts the canonical tail in the same
exterior ball on every closed ray starting at or beyond one. -/
theorem uniform_interface_jets (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ D : ℝ, 0 < D ∧ ∀ (β : Ioo (0 : ℝ) 4), β ∈ J → ∀ K : Ioi (0 : ℝ), 1 ≤ (K : ℝ) →
      ∃ u : ExteriorC2Space β K, ‖u‖ ≤ D ∧ atInterface u := by
  choose B hB hb using uniform_interface_order J hJ
  refine ⟨∑ j, B j, Finset.sum_pos (fun j _ => hB j) Finset.univ_nonempty, ?_⟩
  intro β hβ K hK
  obtain ⟨hsH, hsG⟩ := scalar_profiles_contDiff β
  obtain ⟨u, hu, hn⟩ := exists_jet_of_bounds
    (wG := expWeight (K : ℝ) (Real.sqrt 2))
    (wH := expWeight (K : ℝ) (Real.sqrt (2 * (β : ℝ))))
    (G := fun j => iteratedDeriv j.val (interfaceOrbit β).2)
    (H := fun j => iteratedDeriv j.val (eta β))
    B (fun y => (expWeight_pos _ _ y).ne') (fun y => (expWeight_pos _ _ y).ne')
    (fun j => (hB j).le)
    (fun j => ((contDiff_infty.mp hsG j.val).continuous_iteratedDeriv' j.val).continuousOn)
    (fun j => ((contDiff_infty.mp hsH j.val).continuous_iteratedDeriv' j.val).continuousOn)
    (jet_deriv_within hsG K) (jet_deriv_within hsH K)
    (fun j y => hb j β hβ y (hK.trans y.property))
  refine ⟨u, hn, ?_⟩
  intro y
  have h₀ := hu 0 y
  have h₁ := hu 1 y
  simp only [Fin.val_zero, iteratedDeriv_zero] at h₀
  simp only [Fin.val_one, iteratedDeriv_one, eta_deriv] at h₁
  exact ⟨h₀.1, h₀.2, h₁⟩

end GiantVortex.RightTail
end
