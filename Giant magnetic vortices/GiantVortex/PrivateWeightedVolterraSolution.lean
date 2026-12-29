module

public import GiantVortex.PrivateVolterraFactorial
public import GiantVortex.PrivateWeightedVolterra

/-! The no-smallness weighted-L1 Volterra solution, with its literal integral
equation, boundary normalization, exponential estimate, and bounded uniqueness. -/

public section

open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateWeightedVolterraSolution

open PrivateVolterraOperator PrivateVolterraFactorial PrivateWeightedVolterra

variable {c : ℝ} (K : ℝ → ℝ → ℝ) (q : C(Iic c, ℝ))

theorem density_mass (x : ℝ) :
    cumulativeMass (density q) x =
      16 * ∫ t in Iic x, weight t * |clampScalar q t| := by
  change (∫ t in Iic x, 16 * weight t * |clampScalar q t|) = _
  simp_rw [mul_assoc]
  exact integral_const_mul 16 _

theorem exists_unique_solution
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ 16 * weight t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (hq : IntegrableOn (fun t => weight t * |clampScalar q t|) (Iic c)) :
    ∃ w : Iic c →ᵇ ℝ,
      (∀ x : Iic c, w x = 1 + ∫ t in Iic (x : ℝ),
        K x t * clampScalar q t * extend c w t) ∧
      Tendsto w (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 1) ∧
      (∀ x : Iic c,
        ‖w x - 1‖ ≤
          16 * (∫ t in Iic (x : ℝ), weight t * |clampScalar q t|) *
            Real.exp (16 * ∫ t in Iic (x : ℝ), weight t * |clampScalar q t|)) ∧
      (∀ v : Iic c →ᵇ ℝ,
        (∀ x : Iic c, v x = 1 + ∫ t in Iic (x : ℝ),
          K x t * clampScalar q t * extend c v t) → v = w) ∧
      ‖w‖ ≤ Real.exp (16 * ∫ t in Iic c, weight t * |clampScalar q t|) := by
  let Kq := weightedKernel K q
  have hcK : Continuous (fun p : ℝ × ℝ => Kq p.1 p.2) :=
    weightedKernel_continuous K q hK
  have hid : IntegrableOn (density q) (Iic c) := density_integrable q hq
  have hbd : ∀ x ≤ c, ∀ t ≤ c, ‖Kq x t‖ ≤ density q t :=
    norm_weightedKernel_le K q hb
  have hzd : ∀ x ≤ c, ∀ t, x < t → Kq x t = 0 := weightedKernel_eq_zero K q hz
  let w : Iic c →ᵇ ℝ := solution hcK hid hbd
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have he := congrArg (fun f : Iic c →ᵇ ℝ => f x)
      (solution_eq_one_add hcK (density_continuous q)
        (fun t _ => density_nonneg q t) hid hbd hzd)
    change w x = 1 + value c Kq w x at he
    rw [value_eq_triangle hzd] at he
    exact he
  · exact solution_tendsto_one hcK (density_continuous q)
      (fun t _ => density_nonneg q t) hid hbd hzd
  · intro x
    have he := norm_solution_sub_one_le_mass hcK (density_continuous q)
      (fun t _ => density_nonneg q t) hid hbd hzd x
    rw [density_mass q x] at he
    exact he
  · intro v hv
    apply solution_unique hcK (density_continuous q)
      (fun t _ => density_nonneg q t) hid hbd hzd v
    apply BoundedContinuousFunction.ext
    intro x
    change v x = 1 + value c Kq v x
    rw [value_eq_triangle hzd]
    exact hv x
  · have he := norm_solution_le_exp hcK (density_continuous q)
      (fun t _ => density_nonneg q t) hid hbd hzd
    rw [density_mass q c] at he
    exact he

end GiantVortex.PrivateWeightedVolterraSolution

end
