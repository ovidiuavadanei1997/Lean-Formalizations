module

public import GiantVortex.CoupledTailForcing
public import GiantVortex.RightGreenResponse
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual coupled upper-tail integral as a bounded continuous linear
operator on one fixed BCF space. Valid input data contain no response or
lifting theorem. All analytic fields of the output are proved below. -/

public section

open MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction

namespace GiantVortex.CoupledJostOperator

/-- Exactly the generic coefficient/rate assumptions, on a genuine typed ray.
There are no convergence, output-continuity, linearity or operator-bound fields. -/
structure Data (Y : ℝ) where
  m : Fin 2 → ℝ
  r : Fin 2 → ℝ
  σ : ℝ
  M : ℝ
  Q : Fin 2 → Fin 2 → C(Ici Y, ℝ)
  rate_pos : ∀ i, 0 < m i
  weight_ge : ∀ i, m i ≤ r i
  gain_pos : 0 < σ
  M_nonneg : 0 ≤ M
  row_bound : ∀ (i : Fin 2) (s : Ici Y),
    (∑ k : Fin 2, |Q i k s| * Real.exp ((r i - r k) * (s : ℝ))) ≤
      M * Real.exp (-σ * (s : ℝ))

/-- The actual Green rate gap follows from the valid data, including r_i=m_i. -/
theorem gap_pos {Y : ℝ} (d : Data Y) (i : Fin 2) :
    0 < (d.r i + d.σ) ^ 2 - d.m i ^ 2 := by
  have hp : d.m i < d.r i + d.σ := by linarith [d.weight_ge i, d.gain_pos]
  have h := mul_pos (sub_pos.mpr hp)
    (by linarith [d.rate_pos i] : 0 < d.r i + d.σ + d.m i)
  nlinarith only [h]

/-- Literal finite maximum of the two actual positive-denominator bounds. -/
@[expose] noncomputable def bound {Y : ℝ} (d : Data Y) : ℝ :=
  max (d.M * Real.exp (-d.σ * Y) / ((d.r 0 + d.σ) ^ 2 - d.m 0 ^ 2))
    (d.M * Real.exp (-d.σ * Y) / ((d.r 1 + d.σ) ^ 2 - d.m 1 ^ 2))

theorem bound_nonneg {Y : ℝ} (d : Data Y) : 0 ≤ bound d :=
  le_trans (div_nonneg (mul_nonneg d.M_nonneg (Real.exp_pos _).le) (gap_pos d 0).le)
    (le_max_left _ _)

/-- Every actual input produces genuinely convergent scalar Green integrands. -/
theorem integrableOn_integrand {Y : ℝ} (d : Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (y : Ici Y) (i : Fin 2) :
    IntegrableOn (fun s : ℝ => Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
      CoupledTailForcing.forcingAux Y d.r d.Q F i s) (Ici (y : ℝ)) := by
  apply RightGreen.integrableOn_sinh_mul_of_bound (p := d.r i + d.σ) (y := (y : ℝ))
    (d.rate_pos i) (by linarith [d.weight_ge i, d.gain_pos])
    (mul_nonneg d.M_nonneg (norm_nonneg F))
  · exact (CoupledTailForcing.continuous_forcingAux Y d.r d.Q F i).aestronglyMeasurable
  · intro s hs
    exact CoupledTailForcing.abs_forcingAux_le d.row_bound F i s (le_trans y.property hs)

/-- Literal integral values, only at typed source points and valid rate data.
The preceding theorem establishes convergence on this whole carrier. -/
@[expose] noncomputable def value {Y : ℝ} (d : Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (y : Ici Y) : Fin 2 → ℝ := fun i =>
  Real.exp (d.r i * (y : ℝ)) *
    (∫ s : ℝ in Ici (y : ℝ), Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
      CoupledTailForcing.forcingAux Y d.r d.Q F i s)

/-- Actual scalar response continuity gives continuous vector output. -/
theorem continuous_value {Y : ℝ} (d : Data Y) (F : Ici Y →ᵇ (Fin 2 → ℝ)) :
    Continuous (value d F) := by
  unfold value
  apply continuous_pi
  intro i
  have hc := RightGreenResponse.right_response_endpoint_jets
    (q := d.m i) (p := d.r i + d.σ) (M := d.M * ‖F‖) (Y := Y)
    (d.rate_pos i) (by linarith [d.weight_ge i, d.gain_pos])
    (mul_nonneg d.M_nonneg (norm_nonneg F))
    (CoupledTailForcing.continuous_forcingAux Y d.r d.Q F i).continuousOn
    (fun s hs => CoupledTailForcing.abs_forcingAux_le d.row_bound F i s hs)
  exact (by fun_prop : Continuous (fun y : Ici Y => Real.exp (d.r i * (y : ℝ)))).mul
    hc.1.domRestrict

/-- The scalar integral estimate yields a uniform genuine output norm bound. -/
theorem norm_value_le {Y : ℝ} (d : Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) (y : Ici Y) :
    ‖value d F y‖ ≤ bound d * ‖F‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (bound_nonneg d) (norm_nonneg F))).mpr
  intro i
  have hb := RightGreen.abs_integral_sinh_mul_le
    (q := d.m i) (p := d.r i + d.σ) (M := d.M * ‖F‖) (y := (y : ℝ))
    (d.rate_pos i) (by linarith [d.weight_ge i, d.gain_pos])
    (mul_nonneg d.M_nonneg (norm_nonneg F))
    (CoupledTailForcing.continuous_forcingAux Y d.r d.Q F i).aestronglyMeasurable
    (fun s hs => CoupledTailForcing.abs_forcingAux_le d.row_bound F i s
      (le_trans y.property hs))
  have he : Real.exp (d.r i * (y : ℝ)) *
      Real.exp (-(d.r i + d.σ) * (y : ℝ)) = Real.exp (-d.σ * (y : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hem : Real.exp (-d.σ * (y : ℝ)) ≤ Real.exp (-d.σ * Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left y.property (neg_nonpos.mpr d.gain_pos.le))
  have hi : d.M * Real.exp (-d.σ * Y) / ((d.r i + d.σ) ^ 2 - d.m i ^ 2) ≤ bound d := by
    unfold bound
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [value, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (d.r i * (y : ℝ)) *
        |∫ s : ℝ in Ici (y : ℝ), Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
          CoupledTailForcing.forcingAux Y d.r d.Q F i s| ≤
      Real.exp (d.r i * (y : ℝ)) *
        ((d.M * ‖F‖) * Real.exp (-(d.r i + d.σ) * (y : ℝ)) /
          ((d.r i + d.σ) ^ 2 - d.m i ^ 2)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = (d.M * Real.exp (-d.σ * (y : ℝ)) /
        ((d.r i + d.σ) ^ 2 - d.m i ^ 2)) * ‖F‖ := by
      calc
        _ = (d.M * (Real.exp (d.r i * (y : ℝ)) *
            Real.exp (-(d.r i + d.σ) * (y : ℝ))) /
            ((d.r i + d.σ) ^ 2 - d.m i ^ 2)) * ‖F‖ := by ring
        _ = _ := by rw [he]
    _ ≤ (d.M * Real.exp (-d.σ * Y) / ((d.r i + d.σ) ^ 2 - d.m i ^ 2)) * ‖F‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hem d.M_nonneg)
          (gap_pos d i).le) (norm_nonneg F)
    _ ≤ bound d * ‖F‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg F)

/-- Actual BCF output constructed only after continuity and uniform boundedness. -/
@[expose] noncomputable def BCF {Y : ℝ} (d : Data Y)
    (F : Ici Y →ᵇ (Fin 2 → ℝ)) : Ici Y →ᵇ (Fin 2 → ℝ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (value d F) (continuous_value d F)
    (bound d * ‖F‖) (norm_value_le d F)

theorem BCF_apply {Y : ℝ} (d : Data Y) (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (y : Ici Y) (i : Fin 2) :
    BCF d F y i = Real.exp (d.r i * (y : ℝ)) *
      (∫ s : ℝ in Ici (y : ℝ), Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
        CoupledTailForcing.forcingAux Y d.r d.Q F i s) := rfl

theorem norm_BCF_le {Y : ℝ} (d : Data Y) (F : Ici Y →ᵇ (Fin 2 → ℝ)) :
    ‖BCF d F‖ ≤ bound d * ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (bound_nonneg d) (norm_nonneg F))).mpr
  exact norm_value_le d F

/-- Actual input integrability, rather than an assumed lifting identity,
justifies addition of the improper convolutions. -/
theorem BCF_add {Y : ℝ} (d : Data Y) (F G : Ici Y →ᵇ (Fin 2 → ℝ)) :
    BCF d (F + G) = BCF d F + BCF d G := by
  apply BoundedContinuousFunction.ext
  intro y
  funext i
  change value d (F + G) y i = value d F y i + value d G y i
  unfold value
  simp_rw [CoupledTailForcing.forcingAux_add, mul_add]
  rw [integral_add (integrableOn_integrand d F y i) (integrableOn_integrand d G y i), mul_add]

/-- Arbitrary real scalar multiplication commutes with the actual integral. -/
theorem BCF_smul {Y : ℝ} (d : Data Y) (a : ℝ) (F : Ici Y →ᵇ (Fin 2 → ℝ)) :
    BCF d (a • F) = a • BCF d F := by
  apply BoundedContinuousFunction.ext
  intro y
  funext i
  change value d (a • F) y i = a * value d F y i
  unfold value
  simp_rw [CoupledTailForcing.forcingAux_smul]
  have he :
      (fun s : ℝ => Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
        (a * CoupledTailForcing.forcingAux Y d.r d.Q F i s)) =
      (fun s : ℝ => a * (Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
        CoupledTailForcing.forcingAux Y d.r d.Q F i s)) := by
    funext s
    ring
  rw [he, integral_const_mul]
  ring

/-- Literal continuous-linear integral operator on the one fixed BCF space.
Every output structure field is supplied by the preceding actual proofs. -/
@[expose] noncomputable def operator {Y : ℝ} (d : Data Y) :
    (Ici Y →ᵇ (Fin 2 → ℝ)) →L[ℝ] (Ici Y →ᵇ (Fin 2 → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := BCF d
      map_add' := BCF_add d
      map_smul' := BCF_smul d }
    (bound d) (norm_BCF_le d)

/-- Complete formula on every valid input, source point and channel. -/
theorem operator_apply {Y : ℝ} (d : Data Y) (F : Ici Y →ᵇ (Fin 2 → ℝ))
    (y : Ici Y) (i : Fin 2) :
    operator d F y i = Real.exp (d.r i * (y : ℝ)) *
      (∫ s : ℝ in Ici (y : ℝ), Real.sinh (d.m i * (s - (y : ℝ))) / d.m i *
        CoupledTailForcing.forcingAux Y d.r d.Q F i s) := rfl

/-- Exact finite maximum bound, derived for the actual constructed operator. -/
theorem norm_operator_le {Y : ℝ} (d : Data Y) :
    ‖operator d‖ ≤
      max (d.M * Real.exp (-d.σ * Y) / ((d.r 0 + d.σ) ^ 2 - d.m 0 ^ 2))
        (d.M * Real.exp (-d.σ * Y) / ((d.r 1 + d.σ) ^ 2 - d.m 1 ^ 2)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg d)
  exact norm_BCF_le d

end GiantVortex.CoupledJostOperator

end
