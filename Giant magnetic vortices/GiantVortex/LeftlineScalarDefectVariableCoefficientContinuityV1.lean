module

public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-! Joint continuity for the literal rescaled scalar potential while its
coefficient j varies. Both source coefficients1,3 therefore share one actual
parameter carrier and the already proved common Gaussian bound. -/

public section

open Set

namespace GiantVortex.LeftlineScalarDefectVariableCoefficientContinuityV1

open LeftlineInterfaceBackgroundJointContinuityV1

theorem rescaled_scalar_defect_all_joint_continuous
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    Continuous (fun z : (J × ℝ) × ℝ =>
      (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)))⁻¹ *
        ((interfaceOrbit (z.1.1 : Ioo (0 : ℝ) 4)).2
            (z.2 / Real.sqrt (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2 -
          (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)) *
            (z.2 / Real.sqrt (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2 +
          z.1.2 * (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)) *
            (interfaceOrbit (z.1.1 : Ioo (0 : ℝ) 4)).1
              (z.2 / Real.sqrt (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)))) ^ 2)) := by
  have hb : Continuous (fun z : (J × ℝ) × ℝ => (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ))) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst.fst)
  have hk := Real.continuous_sqrt.comp hb
  have hlam : Continuous (fun z : (J × ℝ) × ℝ =>
      Real.sqrt (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)))) :=
    Real.continuous_sqrt.comp ((continuous_const (y := (2 : ℝ))).mul hk)
  have hln (z : (J × ℝ) × ℝ) :
      Real.sqrt (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr (z.1.1 : Ioo (0 : ℝ) 4).property.1))).ne'
  have hin := continuous_snd.div hlam hln
  have hm : Continuous (fun z : (J × ℝ) × ℝ =>
      (z.1.1, z.2 / Real.sqrt (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ))))) :=
    continuous_fst.fst.prodMk hin
  have hp := (scalar_joint_continuous J hJ).comp hm
  have hg := (gauge_joint_continuous J hJ).comp hm
  have hj : Continuous (fun z : (J × ℝ) × ℝ => z.1.2) := continuous_fst.snd
  have hfactor : Continuous (fun z : (J × ℝ) × ℝ =>
      (2 * Real.sqrt (((z.1.1 : Ioo (0 : ℝ) 4) : ℝ)))⁻¹) :=
    ((continuous_const (y := (2 : ℝ))).mul hk).inv₀
      (fun z => (mul_pos (by norm_num)
        (Real.sqrt_pos.mpr (z.1.1 : Ioo (0 : ℝ) 4).property.1)).ne')
  exact hfactor.mul (((hg.pow 2).sub (hb.mul (hin.pow 2))).add ((hj.mul hb).mul (hp.pow 2)))

end GiantVortex.LeftlineScalarDefectVariableCoefficientContinuityV1

end
