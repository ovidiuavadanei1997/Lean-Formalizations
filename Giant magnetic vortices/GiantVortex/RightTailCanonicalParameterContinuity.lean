module

public import GiantVortex.RightTailCanonicalSharpForcing
public import GiantVortex.RightTailCoefficientContinuity
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailCanonicalParameterContinuity

open RightTailCanonicalInput RightTailCanonicalSharpForcing
local notation "P" => Ioo (0 : ℝ) 4

/-- Every fixed right-ray jet of the actual gauge and defect is continuous on
an arbitrary compactly contained parameter window. -/
theorem fixed_point_jets_continuousOn (J : Set P) (hJ : IsCompact (closure J))
    (j : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    ContinuousOn (fun beta => iteratedDeriv j (eta beta) y) J ∧
      ContinuousOn (fun beta => iteratedDeriv j (interfaceOrbit beta).2 y) J := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  obtain ⟨c, hc, _hb, hcont⟩ := hN J hJ
  have hc' : 0 < c / 2 := by linarith only [hc]
  have hcc' : c / 2 < c := by linarith only [hc]
  have hdiff (beta : P) (hbeta : beta ∈ J) (e : ℝ) (he : 0 < e) :
      ∃ d : ℝ, 0 < d ∧ ∀ alpha ∈ J, dist alpha beta < d →
        |iteratedDeriv j (eta alpha) y - iteratedDeriv j (eta beta) y| +
          |iteratedDeriv j (interfaceOrbit alpha).2 y - iteratedDeriv j (interfaceOrbit beta).2 y| < e := by
    obtain ⟨d, hd, hcontrol⟩ := hcont j (c / 2) hc' hcc' beta hbeta e he
    refine ⟨d, hd, ?_⟩
    intro alpha halpha hnear
    have hnear' : |(alpha : ℝ) - (beta : ℝ)| < d := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hnear
    have h := (hcontrol alpha halpha hnear').2 j le_rfl y (by linarith only [hy])
    change Real.exp (c / 2 * y) *
      (|iteratedDeriv j (eta alpha) y - iteratedDeriv j (eta beta) y| +
        |iteratedDeriv j (interfaceOrbit alpha).2 y - iteratedDeriv j (interfaceOrbit beta).2 y|) < e at h
    have hw : 1 ≤ Real.exp (c / 2 * y) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hc'.le (by linarith only [hy]))
    exact (by
      calc
        _ = 1 * (|iteratedDeriv j (eta alpha) y - iteratedDeriv j (eta beta) y| +
          |iteratedDeriv j (interfaceOrbit alpha).2 y - iteratedDeriv j (interfaceOrbit beta).2 y|) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hw (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ < e := h)
  constructor
  · apply Metric.continuousOn_iff.mpr
    intro beta hbeta e he
    obtain ⟨d, hd, hh⟩ := hdiff beta hbeta e he
    refine ⟨d, hd, ?_⟩
    intro alpha halpha hnear
    rw [Real.dist_eq]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hh alpha halpha hnear)
  · apply Metric.continuousOn_iff.mpr
    intro beta hbeta e he
    obtain ⟨d, hd, hh⟩ := hdiff beta hbeta e he
    refine ⟨d, hd, ?_⟩
    intro alpha halpha hnear
    rw [Real.dist_eq]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hh alpha halpha hnear)

/-- The exact nonlinear forcing, at every fixed right-ray spatial point, is
continuous in the actual parameter. -/
theorem fixed_point_forcing_continuousOn (J : Set P) (hJ : IsCompact (closure J))
    (y : ℝ) (hy : 1 ≤ y) :
    ContinuousOn (fun beta => gaugeForcing beta y) J ∧
      ContinuousOn (fun beta => defectForcing beta y) J := by
  have hv := fixed_point_jets_continuousOn J hJ 0 y hy
  simp only [iteratedDeriv_zero] at hv
  have hb : ContinuousOn (fun beta : P => (beta : ℝ)) J := continuous_subtype_val.continuousOn
  change ContinuousOn (fun beta => (-4 * eta beta y + 2 * eta beta y ^ 2) * (interfaceOrbit beta).2 y) J ∧
    ContinuousOn (fun beta => ((interfaceOrbit beta).2 y ^ 2 - 3 * (beta : ℝ) * eta beta y +
      (beta : ℝ) * eta beta y ^ 2) * eta beta y - (interfaceOrbit beta).2 y ^ 2) J
  exact ⟨((continuousOn_const.mul hv.1).add (continuousOn_const.mul (hv.1.pow 2))).mul hv.2,
    (((hv.2.pow 2).sub ((continuousOn_const.mul hb).mul hv.1)).add (hb.mul (hv.1.pow 2))).mul hv.1 |>.sub (hv.2.pow 2)⟩

end GiantVortex.RightTailCanonicalParameterContinuity

end
