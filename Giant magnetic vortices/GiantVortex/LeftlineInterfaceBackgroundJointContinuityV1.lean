module

public import GiantVortex.InterfaceJacobiCoefficientContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit joint continuity of the actual canonical backgrounds and their
actual first derivatives. It is recovered from the already certified literal
coefficient API and strict scalar positivity, with asymmetric factors2,4 kept. -/

public section

open Set

namespace GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1

open InterfaceJacobiCoefficients

private theorem scalar_pos (β : Ioo (0 : ℝ) 4) (y : ℝ) :
    0 < (interfaceOrbit β).1 y := ((interfaceOrbit_characterization β).2.1 y).1

theorem scalar_joint_continuous
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => (interfaceOrbit (z.1 : Ioo (0 : ℝ) 4)).1 z.2) := by
  have h22 := (InterfaceJacobiCoefficientContinuity.coefficients_joint_continuous J hJ).2.2.2.1
  have hc := Real.continuous_sqrt.comp ((h22.div_const 2).add (continuous_const (y := (1 : ℝ))))
  refine hc.congr ?_
  intro z
  have hid : q22 (z.1 : Ioo (0 : ℝ) 4) z.2 / 2 + 1 =
      (interfaceOrbit (z.1 : Ioo (0 : ℝ) 4)).1 z.2 ^ 2 := by dsimp only [q22]; ring
  change Real.sqrt (q22 (z.1 : Ioo (0 : ℝ) 4) z.2 / 2 + 1) =
    (interfaceOrbit (z.1 : Ioo (0 : ℝ) 4)).1 z.2
  rw [hid, Real.sqrt_sq_eq_abs, abs_of_pos (scalar_pos _ _)]

theorem gauge_joint_continuous
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => (interfaceOrbit (z.1 : Ioo (0 : ℝ) 4)).2 z.2) := by
  have h12 := (InterfaceJacobiCoefficientContinuity.coefficients_joint_continuous J hJ).2.1
  have hphi := scalar_joint_continuous J hJ
  have hc := h12.div ((continuous_const (y := (2 : ℝ))).mul hphi)
    (fun z => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (scalar_pos _ _).ne')
  refine hc.congr ?_
  intro z
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
  dsimp only [q12]
  field_simp [(scalar_pos (z.1 : Ioo (0 : ℝ) 4) z.2).ne']

theorem scalar_velocity_joint_continuous
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => deriv (interfaceOrbit (z.1 : Ioo (0 : ℝ) 4)).1 z.2) := by
  have hd22 := (InterfaceJacobiCoefficientContinuity.coefficients_joint_continuous J hJ).2.2.2.2.2.2.2
  have hc := hd22.div ((continuous_const (y := (4 : ℝ))).mul (scalar_joint_continuous J hJ))
    (fun z => mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (scalar_pos _ _).ne')
  refine hc.congr ?_
  intro z
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
  rw [(deriv_coefficients (z.1 : Ioo (0 : ℝ) 4) z.2).2.2.2]
  field_simp [(scalar_pos (z.1 : Ioo (0 : ℝ) 4) z.2).ne']

theorem gauge_velocity_joint_continuous
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    Continuous (fun z : J × ℝ => deriv (interfaceOrbit (z.1 : Ioo (0 : ℝ) 4)).2 z.2) := by
  have hd12 := (InterfaceJacobiCoefficientContinuity.coefficients_joint_continuous J hJ).2.2.2.2.2.1
  have hphi := scalar_joint_continuous J hJ
  have hgamma := gauge_joint_continuous J hJ
  have hphip := scalar_velocity_joint_continuous J hJ
  have hc := (hd12.sub (((continuous_const (y := (2 : ℝ))).mul hgamma).mul hphip)).div
    ((continuous_const (y := (2 : ℝ))).mul hphi)
    (fun z => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (scalar_pos _ _).ne')
  refine hc.congr ?_
  intro z
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
  rw [(deriv_coefficients (z.1 : Ioo (0 : ℝ) 4) z.2).2.1]
  field_simp [(scalar_pos (z.1 : Ioo (0 : ℝ) 4) z.2).ne']
  ring

end GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1

end
