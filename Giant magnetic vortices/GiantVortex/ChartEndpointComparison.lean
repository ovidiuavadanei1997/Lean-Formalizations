module

public import GiantVortex.IntervalGaussianPointwiseSum
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Endpoint consequences of the four-jet comparison: the physical Cauchy
trace includes the affine-background defect, and the scalar logarithmic slope
uses the common positive amplitude lower bound. -/

public section
namespace GiantVortex.NonlinearLeft

theorem four_coordinate_comparison {b D R a ap g gp : ℝ} (hb : 1 ≤ b)
    (h : |a|+b⁻¹*|ap|+|g|+b⁻¹*|gp| ≤ D/R) :
    |a| ≤ b*D/R ∧ |ap| ≤ b*D/R ∧ |g| ≤ b*D/R ∧ |gp| ≤ b*D/R := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hip : 0 ≤ b⁻¹*|ap| := mul_nonneg (inv_nonneg.mpr hbp.le) (abs_nonneg ap)
  have hig : 0 ≤ b⁻¹*|gp| := mul_nonneg (inv_nonneg.mpr hbp.le) (abs_nonneg gp)
  have ha : |a| ≤ D/R := by linarith only [h,hip,hig,abs_nonneg g]
  have hg : |g| ≤ D/R := by linarith only [h,hip,hig,abs_nonneg a]
  have hap : b⁻¹*|ap| ≤ D/R := by linarith only [h,hig,abs_nonneg a,abs_nonneg g]
  have hgp : b⁻¹*|gp| ≤ D/R := by linarith only [h,hip,abs_nonneg a,abs_nonneg g]
  have hscale : D/R ≤ b*D/R := by
    have hh := le_mul_of_one_le_left ((abs_nonneg a).trans ha) hb
    simpa only [mul_div_assoc] using hh
  have hd : ∀ v : ℝ, b⁻¹*|v| ≤ D/R → |v| ≤ b*D/R := by
    intro v hv
    rw [inv_mul_eq_div] at hv
    exact ((div_le_iff₀ hbp).mp hv).trans_eq (by ring)
  exact ⟨ha.trans hscale,hd ap hap,hg.trans hscale,hd gp hgp⟩

theorem physical_endpoint_comparison {b D R A δ C f fp g gp fm fmp gm gmp G Gp Gm Gmp : ℝ}
    (hb : 1 ≤ b) (hR : 0 < R) (hD : 0 ≤ D) (hA : 0 ≤ A) (hδ : 0 < δ) (hC : δ ≤ C)
    (hG : |G-Gm| ≤ A/R*b^2) (hGp : |Gp-Gmp| ≤ A/R*b)
    (h : |f-fm|+b⁻¹*|fp-fmp|+|g-gm|+b⁻¹*|gp-gmp| ≤ D/R) :
    |fp/C-fmp/C| ≤ (b*D/δ)/R ∧
    ‖(![f,G+g,-fp,-(Gp+gp)] : Fin 4 → ℝ)-![fm,Gm+gm,-fmp,-(Gmp+gmp)]‖ ≤
      (b*D+A*b^2)/R := by
  obtain ⟨hf,hfp,hg,hgp⟩ := four_coordinate_comparison hb h
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hCp : 0 < C := hδ.trans_le hC
  have hs : |fp/C-fmp/C| ≤ (b*D/δ)/R := by
    rw [← sub_div,abs_div,abs_of_pos hCp]
    exact ((div_le_div_of_nonneg_right hfp hCp.le).trans
      (div_le_div_of_nonneg_left (div_nonneg (mul_nonneg hbp.le hD) hR.le) hδ hC)).trans_eq (by ring)
  have hbase : b*D/R ≤ (b*D+A*b^2)/R := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg b))) hR.le
  have hmag : |(G+g)-(Gm+gm)| ≤ (b*D+A*b^2)/R := by
    have hh : |(G+g)-(Gm+gm)| ≤ |G-Gm|+|g-gm| := by
      rw [show G+g-(Gm+gm) = (G-Gm)+(g-gm) by ring]
      exact abs_add_le _ _
    exact (hh.trans (add_le_add hG hg)).trans_eq (by ring)
  have hmagp : |(Gp+gp)-(Gmp+gmp)| ≤ (b*D+A*b^2)/R := by
    have hh : |(Gp+gp)-(Gmp+gmp)| ≤ |Gp-Gmp|+|gp-gmp| := by
      rw [show Gp+gp-(Gmp+gmp) = (Gp-Gmp)+(gp-gmp) by ring]
      exact abs_add_le _ _
    have hb2 : b ≤ b^2 := by nlinarith only [hb]
    have hGp2 := hGp.trans (mul_le_mul_of_nonneg_left hb2 (div_nonneg hA hR.le))
    exact (hh.trans (add_le_add hGp2 hgp)).trans_eq (by ring)
  refine ⟨hs,(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (b*D+A*b^2)/R)).mpr ?_⟩
  intro i
  fin_cases i
  · change |f-fm| ≤ _
    exact hf.trans hbase
  · change |(G+g)-(Gm+gm)| ≤ _
    exact hmag
  · change |-fp- -fmp| ≤ _
    simpa only [neg_sub_neg,abs_sub_comm] using hfp.trans hbase
  · change |-(Gp+gp)- -(Gmp+gmp)| ≤ _
    simpa only [neg_sub_neg,abs_sub_comm] using hmagp

end GiantVortex.NonlinearLeft
end
