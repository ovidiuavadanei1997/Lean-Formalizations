module

public import GiantVortex.InterfaceJostGlobalExtension
public import GiantVortex.GlobalLinearIVP
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical remainder control, genuine channel limits, and independence
of supplied global Jacobi modes. No raw spanning or dimension is presumed. -/

public section

open Set Filter
open scoped Topology BigOperators

namespace GiantVortex.InterfaceJostGlobalModeFacts

open InterfaceSpectralRates InterfaceJostGlobalExtension

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)

/-- The literal physical leading Cauchy vector for either source channel. -/
@[expose] noncomputable def leadingState (β : P) (j : Fin 2) : E :=
  ![if (0 : Fin 2) = j then 1 else 0,
    if (1 : Fin 2) = j then 1 else 0,
    -(mass β 0) * (if (0 : Fin 2) = j then 1 else 0),
    -(mass β 1) * (if (1 : Fin 2) = j then 1 else 0)]

theorem leadingState_apply (β : P) :
    leadingState β 0 = ![1,0,-mass β 0,0] ∧
      leadingState β 1 = ![0,1,0,-mass β 1] := by
  constructor <;> simp [leadingState]

/-- A common denominator and upper rate control position, velocity and
curvature coefficients at once, without losing any exponential rate. -/
theorem three_coefficient_bounds {M Dstar D p Pmax : ℝ}
    (hM : 0 < M) (hDstar : 0 < Dstar) (hD : Dstar ≤ D)
    (hp : 0 ≤ p) (hpP : p ≤ Pmax) (hP : 0 ≤ Pmax) :
    2 * M / D ≤ (2 * M / Dstar) * (1 + Pmax) ^ 2 ∧
    2 * M * p / D ≤ (2 * M / Dstar) * (1 + Pmax) ^ 2 ∧
    2 * M * p ^ 2 / D ≤ (2 * M / Dstar) * (1 + Pmax) ^ 2 := by
  have hA : 0 ≤ 2 * M / Dstar := div_nonneg (mul_nonneg (by norm_num) hM.le) hDstar.le
  have hb : 2 * M / D ≤ 2 * M / Dstar :=
    div_le_div_of_nonneg_left (by positivity) hDstar hD
  have h1 : 1 ≤ (1 + Pmax) ^ 2 := by nlinarith only [hP, sq_nonneg Pmax]
  have h2 : p ≤ (1 + Pmax) ^ 2 := by nlinarith only [hpP, hP, sq_nonneg Pmax]
  have hsq : p ^ 2 ≤ Pmax ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hpP) (add_nonneg hP hp)
    nlinarith only [h]
  have h3 : p ^ 2 ≤ (1 + Pmax) ^ 2 := by nlinarith only [hsq, hP]
  refine ⟨hb.trans ?_, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hA
  · calc
      _ = (2 * M / D) * p := by ring
      _ ≤ (2 * M / Dstar) * (1 + Pmax) ^ 2 := mul_le_mul hb h2 hp hA
  · calc
      _ = (2 * M / D) * p ^ 2 := by ring
      _ ≤ (2 * M / Dstar) * (1 + Pmax) ^ 2 := mul_le_mul hb h3 (sq_nonneg p) hA

/-- An actual faster exponential remainder yields its own-channel
coefficient limit. The supplied function is otherwise unrestricted. -/
theorem normalized_limit_of_bound (f : ℝ → ℝ) (a m p B S : ℝ)
    (hgap : m < p)
    (hb : ∀ y : ℝ, S ≤ y → |f y - a * Real.exp (-m * y)| ≤ B * Real.exp (-p * y)) :
    Tendsto (fun y => Real.exp (m * y) * f y) atTop (𝓝 a) := by
  have hscaled (y : ℝ) (hy : S ≤ y) :
      |Real.exp (m * y) * f y - a| ≤ B * Real.exp (-(p - m) * y) := by
    have he : Real.exp (m * y) * Real.exp (-m * y) = 1 := by
      rw [← Real.exp_add, show m * y + -m * y = 0 by ring, Real.exp_zero]
    have hid : Real.exp (m * y) * f y - a =
        Real.exp (m * y) * (f y - a * Real.exp (-m * y)) := by
      calc
        _ = Real.exp (m * y) * f y - a *
            (Real.exp (m * y) * Real.exp (-m * y)) := by rw [he, mul_one]
        _ = _ := by ring
    rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (m * y) * (B * Real.exp (-p * y)) :=
        mul_le_mul_of_nonneg_left (hb y hy) (Real.exp_pos _).le
      _ = B * (Real.exp (m * y) * Real.exp (-p * y)) := by ring
      _ = B * Real.exp (-(p - m) * y) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have he : Tendsto (fun y : ℝ => Real.exp (-(p - m) * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr hgap)))
  have hzero : Tendsto (fun y => Real.exp (m * y) * f y - a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y : ℝ => B * Real.exp (-(p - m) * y))
    · filter_upwards [eventually_ge_atTop S] with y hy
      rw [Real.norm_eq_abs]
      exact hscaled y hy
    · simpa only [mul_zero] using he.const_mul B
  exact tendsto_sub_nhds_zero_iff.mp hzero

/-- Global IVP uniqueness and the two actual own-channel normalizations
prove independence at every real Cauchy time, without raw dimension/span. -/
theorem linearIndependent_of_channel_limits (β : P)
    (U : Fin 2 → {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β V})
    (hlim : ∀ j i : Fin 2,
      Tendsto (fun y => Real.exp (mass β i * y) *
        (![ (U j).val.1 y, (U j).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i = j then (1 : ℝ) else 0))) (Y : ℝ) :
    LinearIndependent ℝ (fun j : Fin 2 => cauchyState β (U j) Y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let Z : ℝ → E := fun y => a 0 • cauchyState β (U 0) y + a 1 • cauchyState β (U 1) y
  have hinit : Z Y = 0 := by simpa only [Fin.sum_univ_two] using ha
  have hDZ (y : ℝ) : HasDerivAt Z (InterfaceJacobiMatrix.field β y (Z y)) y := by
    have h := ((cauchyState_hasDerivAt β (U 0) y).const_smul (a 0)).fun_add
      ((cauchyState_hasDerivAt β (U 1) y).const_smul (a 1))
    apply h.congr_deriv
    simp only [Z, map_add, map_smul]
  obtain ⟨W, _, hUnique⟩ := LinearIVP.existsUnique_global_linear_ivp
    (InterfaceJacobiMatrix.field β) (InterfaceJacobiMatrix.continuous_field β) Y (0 : E)
  have hZW : Z = W := hUnique Z ⟨hinit, hDZ⟩
  have h0W : (fun _ : ℝ => (0 : E)) = W := by
    apply hUnique
    refine ⟨rfl, ?_⟩
    intro y
    simpa only [map_zero] using hasDerivAt_const y (0 : E)
  have hZ0 : Z = fun _ => 0 := hZW.trans h0W.symm
  have hcombo (k : Fin 2) (y : ℝ) :
      a 0 * (![ (U 0).val.1 y, (U 0).val.2 y] : Fin 2 → ℝ) k +
        a 1 * (![ (U 1).val.1 y, (U 1).val.2 y] : Fin 2 → ℝ) k = 0 := by
    fin_cases k
    · have h := congrFun (congrFun hZ0 y) 0
      exact h
    · have h := congrFun (congrFun hZ0 y) 1
      exact h
  have hc (k : Fin 2) :
      a 0 * (if k = 0 then (1 : ℝ) else 0) +
        a 1 * (if k = 1 then (1 : ℝ) else 0) = 0 := by
    have ht := ((hlim 0 k).const_mul (a 0)).add ((hlim 1 k).const_mul (a 1))
    have hf : (fun y : ℝ => a 0 * (Real.exp (mass β k * y) *
        (![ (U 0).val.1 y, (U 0).val.2 y] : Fin 2 → ℝ) k) +
        a 1 * (Real.exp (mass β k * y) *
        (![ (U 1).val.1 y, (U 1).val.2 y] : Fin 2 → ℝ) k)) = fun _ => 0 := by
      funext y
      calc
        _ = Real.exp (mass β k * y) *
            (a 0 * (![ (U 0).val.1 y, (U 0).val.2 y] : Fin 2 → ℝ) k +
             a 1 * (![ (U 1).val.1 y, (U 1).val.2 y] : Fin 2 → ℝ) k) := by ring
        _ = 0 := by rw [hcombo k y, mul_zero]
    rw [hf] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  fin_cases i
  · simpa using hc 0
  · simpa using hc 1

end GiantVortex.InterfaceJostGlobalModeFacts

end
