module

public import GiantVortex.PolynomialRemainderEstimates
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The geometric residual polynomial and its derivative for arbitrary jets.
No radial equation or radial minimizer estimate is asserted in this module. -/

noncomputable section
@[expose] public section
namespace GiantVortex.GeometricResidualPolynomial
local notation "E" => EuclideanSpace ℝ (Fin 2)

def value (d : ℝ) (u v : E) : E :=
  WithLp.toLp 2 ![-d * v 0, -d * v 1 + d ^ 2 * u 1]

def first (d : ℝ) (u v w : E) : E :=
  WithLp.toLp 2 ![d ^ 2 * v 0 - d * w 0,
    -d * w 1 + 2 * d ^ 2 * v 1 - 2 * d ^ 3 * u 1]

theorem hasDerivAt_value {d : ℝ → ℝ} {u v w : ℝ → E} {x : ℝ}
    (hd : HasDerivAt d (-(d x) ^ 2) x)
    (hu : HasDerivAt u (v x) x) (hv : HasDerivAt v (w x) x) :
    HasDerivAt (fun t => value (d t) (u t) (v t))
      (first (d x) (u x) (v x) (w x)) x := by
  have huc (i : Fin 2) : HasDerivAt (fun t => u t i) (v x i) x :=
    (PiLp.hasFDerivAt_apply 2 (u x) i).comp_hasDerivAt x hu
  have hvc (i : Fin 2) : HasDerivAt (fun t => v t i) (w x i) x :=
    (PiLp.hasFDerivAt_apply 2 (v x) i).comp_hasDerivAt x hv
  unfold value first
  change HasDerivAt (WithLp.toLp 2 ∘ (fun t => ![-d t * v t 0, -d t * v t 1 + (d t) ^ 2 * u t 1]))
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
      ![(d x) ^ 2 * v x 0 - d x * w x 0,
        -d x * w x 1 + 2 * (d x) ^ 2 * v x 1 - 2 * (d x) ^ 3 * u x 1]) x
  apply (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt x
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert hd.neg.mul (hvc 0) using 1
    · rfl
    · dsimp
      ring
  · convert (hd.neg.mul (hvc 1)).add ((hd.pow 2).mul (huc 1)) using 1
    · rfl
    · dsimp
      ring

theorem norm_value_le {d M : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hM : 0 ≤ M)
    (u v : E) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : ‖value d u v‖ ≤ 3 * d * M := by
  have hu1 := (PiLp.norm_apply_le u 1).trans hu
  have hv0 := (PiLp.norm_apply_le v 0).trans hv
  have hv1 := (PiLp.norm_apply_le v 1).trans hv
  have hd2 : d ^ 2 ≤ d := by nlinarith only [hd, hd1]
  have h0 : ‖(value d u v) 0‖ ≤ d * M := by
    change ‖-d * v 0‖ ≤ _
    simpa only [norm_mul, norm_neg, Real.norm_of_nonneg hd] using
      mul_le_mul_of_nonneg_left hv0 hd
  have h1 : ‖(value d u v) 1‖ ≤ 2 * d * M := by
    change ‖-d * v 1 + d ^ 2 * u 1‖ ≤ _
    calc
      _ ≤ ‖-d * v 1‖ + ‖d ^ 2 * u 1‖ := norm_add_le _ _
      _ = d * ‖v 1‖ + d ^ 2 * ‖u 1‖ := by
        rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hd,
          Real.norm_of_nonneg (sq_nonneg d)]
      _ ≤ d * M + d * M := add_le_add (mul_le_mul_of_nonneg_left hv1 hd)
        ((mul_le_mul_of_nonneg_left hu1 (sq_nonneg d)).trans
          (mul_le_mul_of_nonneg_right hd2 hM))
      _ = _ := by ring
  exact (PolynomialRemainderEstimates.norm_two_le _).trans
    ((add_le_add h0 h1).trans_eq (by ring))

theorem norm_first_le {d M : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (u v w : E) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖first d u v w‖ ≤ 7 * d * M := by
  have hd2 : d ^ 2 ≤ d := by nlinarith only [hd, hd1]
  have hd3 : d ^ 3 ≤ d := by
    calc
      d ^ 3 = d ^ 2 * d := by ring
      _ ≤ d * d := mul_le_mul_of_nonneg_right hd2 hd
      _ ≤ d := by simpa only [pow_two] using hd2
  have hs {k : ℝ} (hk : 0 ≤ k) (hkd : k ≤ d) (z : E) (hz : ‖z‖ ≤ M) (i : Fin 2) :
      ‖k * z i‖ ≤ d * M := by
    rw [norm_mul, Real.norm_of_nonneg hk]
    exact mul_le_mul hkd ((PiLp.norm_apply_le z i).trans hz) (norm_nonneg _) hd
  have h0 : ‖(first d u v w) 0‖ ≤ 2 * d * M := by
    change ‖d ^ 2 * v 0 - d * w 0‖ ≤ _
    exact (norm_sub_le _ _).trans ((add_le_add (hs (sq_nonneg d) hd2 v hv 0)
      (hs hd le_rfl w hw 0)).trans_eq (by ring))
  have h1 : ‖(first d u v w) 1‖ ≤ 5 * d * M := by
    change ‖-d * w 1 + 2 * d ^ 2 * v 1 - 2 * d ^ 3 * u 1‖ ≤ _
    have h2 : ‖2 * d ^ 2 * v 1‖ ≤ 2 * (d * M) := by
      rw [mul_assoc, norm_mul, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hs (sq_nonneg d) hd2 v hv 1) (by norm_num)
    have h3 : ‖2 * d ^ 3 * u 1‖ ≤ 2 * (d * M) := by
      rw [mul_assoc, norm_mul, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hs (pow_nonneg hd 3) hd3 u hu 1) (by norm_num)
    have h4 : ‖-d * w 1‖ ≤ d * M := by
      simpa only [neg_mul, norm_neg] using hs hd le_rfl w hw 1
    exact (norm_sub_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add h4 h2)) h3).trans_eq (by ring))
  exact (PolynomialRemainderEstimates.norm_two_le _).trans
    ((add_le_add h0 h1).trans_eq (by ring))

theorem contDiffOn_value {s : Set ℝ} {d : ℝ → ℝ} {u v : ℝ → E}
    (hd : ContDiffOn ℝ 1 d s) (hu : ContDiffOn ℝ 1 u s) (hv : ContDiffOn ℝ 1 v s) :
    ContDiffOn ℝ 1 (fun t => value (d t) (u t) (v t)) s := by
  unfold value
  apply PiLp.contDiff_toLp.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

theorem continuousOn_first {s : Set ℝ} {d : ℝ → ℝ} {u v w : ℝ → E}
    (hd : ContinuousOn d s) (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hw : ContinuousOn w s) :
    ContinuousOn (fun t => first (d t) (u t) (v t) (w t)) s := by
  unfold first
  fun_prop

end GiantVortex.GeometricResidualPolynomial
end
