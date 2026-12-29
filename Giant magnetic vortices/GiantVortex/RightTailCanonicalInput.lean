module

public import GiantVortex.Frozen.InterfaceUniformTailsV1
public import GiantVortex.InterfaceSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual canonical scalar data for the right-tail argument. All profile
regularity, signs, equations and coarse estimates are consumed from proved
lower declarations; no sharp asymptotic is assumed or asserted. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailCanonicalInput

local notation "P" => Ioo (0 : ℝ) 4

/-- The literal scalar defect. -/
@[expose] noncomputable def eta (beta : P) (y : ℝ) : ℝ := 1 - (interfaceOrbit beta).1 y

/-- The exact gauge perturbation coefficient. -/
@[expose] noncomputable def qGauge (beta : P) (y : ℝ) : ℝ :=
  -4 * eta beta y + 2 * eta beta y ^ 2

/-- The exact defect perturbation coefficient, with the positive gauge square. -/
@[expose] noncomputable def qDefect (beta : P) (y : ℝ) : ℝ :=
  (interfaceOrbit beta).2 y ^ 2 - 3 * (beta : ℝ) * eta beta y +
    (beta : ℝ) * eta beta y ^ 2

/-- Canonical characterization supplies the actual BVP on the same pair. -/
theorem orbit_solution (beta : P) : InterfaceSolution beta (interfaceOrbit beta) :=
  ((interfaceOrbit_characterization beta).1 _).mpr rfl

/-- The two canonical scalar profiles are smooth. -/
theorem scalar_profiles_contDiff (beta : P) :
    ContDiff ℝ ∞ (eta beta) ∧ ContDiff ℝ ∞ (interfaceOrbit beta).2 := by
  have hU := orbit_solution beta
  have hs := InterfaceSmoothness.contDiff_infty_profiles (beta : ℝ)
    (interfaceOrbit beta).1 (interfaceOrbit beta).2 hU.1 hU.2.1
    (fun y => ⟨hU.2.2.1 y, hU.2.2.2.1 y⟩)
  exact ⟨contDiff_const.sub hs.1, hs.2⟩

/-- The defect derivative is the negative scalar derivative. -/
theorem eta_deriv (beta : P) : deriv (eta beta) = fun y => -deriv (interfaceOrbit beta).1 y := by
  funext y
  exact deriv_const_sub 1

/-- Source signs transfer to the actual gauge and defect. -/
theorem scalar_signs (beta : P) (y : ℝ) :
    0 < eta beta y ∧ eta beta y < 1 ∧ 0 < (interfaceOrbit beta).2 y ∧
      deriv (eta beta) y < 0 ∧ deriv (interfaceOrbit beta).2 y < 0 := by
  have hs := (interfaceOrbit_characterization beta).2.1 y
  rw [eta_deriv]
  dsimp only [eta]
  exact ⟨by linarith only [hs.2.1], by linarith only [hs.1], hs.2.2.2.1,
    neg_neg_of_pos hs.2.2.1, hs.2.2.2.2.2.1⟩

/-- The actual gauge equation in scalar constant-mass form. -/
theorem gauge_scalar_equation (beta : P) (y : ℝ) :
    deriv (deriv (interfaceOrbit beta).2) y =
      (Real.sqrt 2) ^ 2 * (interfaceOrbit beta).2 y + qGauge beta y * (interfaceOrbit beta).2 y := by
  rw [(orbit_solution beta).2.2.2.1 y, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [qGauge, eta]
  ring

/-- The actual defect equation, including its negative gauge-square forcing. -/
theorem defect_scalar_equation (beta : P) (y : ℝ) :
    deriv (deriv (eta beta)) y =
      (Real.sqrt (2 * (beta : ℝ))) ^ 2 * eta beta y +
        qDefect beta y * eta beta y - (interfaceOrbit beta).2 y ^ 2 := by
  rw [eta_deriv]
  change deriv (-(deriv (interfaceOrbit beta).1)) y = _
  rw [deriv.neg, (orbit_solution beta).2.2.1 y,
    Real.sq_sqrt (mul_nonneg (by norm_num) beta.property.1.le)]
  dsimp only [qDefect, eta]
  ring

/-- The literal scalar coefficients inherit global smoothness. -/
theorem coefficients_contDiff (beta : P) :
    ContDiff ℝ ∞ (qGauge beta) ∧ ContDiff ℝ ∞ (qDefect beta) := by
  have hs := scalar_profiles_contDiff beta
  exact ⟨(contDiff_const.mul hs.1).add (contDiff_const.mul (hs.1.pow 2)),
    ((hs.2.pow 2).sub (contDiff_const.mul hs.1)).add (contDiff_const.mul (hs.1.pow 2))⟩

/-- Compact parameter sets have common coarse first-jet and coefficient
amplitudes on the original fixed ray. Empty sets require no default profile. -/
theorem exists_uniform_coarse_scalar_bounds (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ c C Q : ℝ, 0 < c ∧ 0 < C ∧ 0 < Q ∧
      ∀ beta ∈ J, ∀ y : ℝ, 1 ≤ y →
        (|(interfaceOrbit beta).2 y| + |deriv (interfaceOrbit beta).2 y| ≤ C * Real.exp (-c * y)) ∧
        (|eta beta y| + |deriv (eta beta) y| ≤ C * Real.exp (-c * y)) ∧
        |qGauge beta y| ≤ Q * Real.exp (-c * y) ∧
        |qDefect beta y| ≤ Q * Real.exp (-c * y) := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  obtain ⟨c, hc, hest, _⟩ := hN J hJ
  obtain ⟨C0, hC0, hzero⟩ := hest 0
  obtain ⟨C1, hC1, hone⟩ := hest 1
  let C : ℝ := C0 + C1
  let Q : ℝ := C ^ 2 + 22 * C
  have hC : 0 < C := add_pos hC0 hC1
  have hQ : 0 < Q := by dsimp only [Q];positivity
  refine ⟨c, C, Q, hc, hC, hQ, ?_⟩
  intro beta hbeta y hy
  have h0 : |eta beta y| + |(interfaceOrbit beta).2 y| ≤ C0 * Real.exp (-c * y) :=
    (hzero beta hbeta).2 y hy
  have h1 : |deriv (eta beta) y| + |deriv (interfaceOrbit beta).2 y| ≤ C1 * Real.exp (-c * y) := by
    rw [eta_deriv]
    simpa only [iteratedDeriv_one, deriv_const_sub] using (hone beta hbeta).2 y hy
  have hsum : |eta beta y| + |(interfaceOrbit beta).2 y| +
      (|deriv (eta beta) y| + |deriv (interfaceOrbit beta).2 y|) ≤ C * Real.exp (-c * y) := by
    simpa only [C, add_mul] using add_le_add h0 h1
  have hg : |(interfaceOrbit beta).2 y| + |deriv (interfaceOrbit beta).2 y| ≤ C * Real.exp (-c * y) := by
    linarith only [hsum, abs_nonneg (eta beta y), abs_nonneg (deriv (eta beta) y)]
  have he : |eta beta y| + |deriv (eta beta) y| ≤ C * Real.exp (-c * y) := by
    linarith only [hsum, abs_nonneg ((interfaceOrbit beta).2 y), abs_nonneg (deriv (interfaceOrbit beta).2 y)]
  have hs := scalar_signs beta y
  have heta : eta beta y ≤ C * Real.exp (-c * y) := by
    rw [abs_of_pos hs.1] at he
    linarith only [he, abs_nonneg (deriv (eta beta) y)]
  have hget : (interfaceOrbit beta).2 y ≤ C * Real.exp (-c * y) := by
    rw [abs_of_pos hs.2.2.1] at hg
    linarith only [hg, abs_nonneg (deriv (interfaceOrbit beta).2 y)]
  have hexp : Real.exp (-c * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) (by linarith only [hy]))
  have hgC : (interfaceOrbit beta).2 y ≤ C :=
    hget.trans ((mul_le_mul_of_nonneg_left hexp hC.le).trans_eq (mul_one C))
  have hgsq : (interfaceOrbit beta).2 y ^ 2 ≤ C ^ 2 * Real.exp (-c * y) := by
    calc
      _ = (interfaceOrbit beta).2 y * (interfaceOrbit beta).2 y := by ring
      _ ≤ C * (interfaceOrbit beta).2 y := mul_le_mul_of_nonneg_right hgC hs.2.2.1.le
      _ ≤ C * (C * Real.exp (-c * y)) := mul_le_mul_of_nonneg_left hget hC.le
      _ = _ := by ring
  have hetasq : eta beta y ^ 2 ≤ eta beta y := by nlinarith only [hs.1, hs.2.1]
  have hqg : |qGauge beta y| ≤ 6 * eta beta y := by
    have ha := abs_add_le (-4 * eta beta y) (2 * eta beta y ^ 2)
    simp only [abs_mul, abs_of_pos hs.1, abs_of_nonneg (sq_nonneg (eta beta y)),
      abs_of_nonpos (by norm_num : (-4 : ℝ) ≤ 0), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha
    dsimp only [qGauge]
    linarith only [ha, hetasq]
  have hqh : |qDefect beta y| ≤ (interfaceOrbit beta).2 y ^ 2 + 16 * eta beta y := by
    have hsub : |(interfaceOrbit beta).2 y ^ 2 - 3 * (beta : ℝ) * eta beta y| ≤
        |(interfaceOrbit beta).2 y ^ 2| + |3 * (beta : ℝ) * eta beta y| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((interfaceOrbit beta).2 y ^ 2) (-(3 * (beta : ℝ) * eta beta y))
    have ha := (abs_add_le ((interfaceOrbit beta).2 y ^ 2 - 3 * (beta : ℝ) * eta beta y)
      ((beta : ℝ) * eta beta y ^ 2)).trans (add_le_add hsub (le_refl _))
    rw [abs_of_nonneg (sq_nonneg ((interfaceOrbit beta).2 y)), abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) beta.property.1.le) hs.1.le),
      abs_of_nonneg (mul_nonneg beta.property.1.le (sq_nonneg (eta beta y)))] at ha
    have hb1 := mul_le_mul_of_nonneg_right beta.property.2.le hs.1.le
    have hb2 := mul_le_mul_of_nonneg_right beta.property.2.le (sq_nonneg (eta beta y))
    dsimp only [qDefect]
    nlinarith only [ha, hb1, hb2, hetasq]
  refine ⟨hg, he, ?_, ?_⟩
  · have ha := hqg.trans (mul_le_mul_of_nonneg_left heta (by norm_num : (0 : ℝ) ≤ 6))
    have hcoef : 6 * C ≤ Q := by dsimp only [Q];nlinarith only [sq_nonneg C, hC]
    calc
      _ ≤ 6 * (C * Real.exp (-c * y)) := ha
      _ = (6 * C) * Real.exp (-c * y) := by ring
      _ ≤ Q * Real.exp (-c * y) := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
  · have ha := hqh.trans (add_le_add hgsq (mul_le_mul_of_nonneg_left heta (by norm_num : (0 : ℝ) ≤ 16)))
    have hcoef : C ^ 2 + 16 * C ≤ Q := by dsimp only [Q];linarith only [hC]
    calc
      _ ≤ C ^ 2 * Real.exp (-c * y) + 16 * (C * Real.exp (-c * y)) := ha
      _ = (C ^ 2 + 16 * C) * Real.exp (-c * y) := by ring
      _ ≤ Q * Real.exp (-c * y) := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le

end GiantVortex.RightTailCanonicalInput

end
