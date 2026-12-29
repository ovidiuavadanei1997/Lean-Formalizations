module

public import GiantVortex.PrivateVolterraSeries
public import GiantVortex.PrivateVolterraMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Analytic factorial iteration for the literal finite-mass triangular
integral, followed by its convergent Neumann solution. -/

public section

open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateVolterraFactorial

open PrivateVolterraOperator PrivateVolterraSeries PrivateVolterraMass

variable {c : ℝ} {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ}

theorem norm_iterate_apply_le
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (f : Iic c →ᵇ ℝ) (n : ℕ) (x : Iic c) :
    ‖((operator hK hi hb : (Iic c →ᵇ ℝ) → (Iic c →ᵇ ℝ))^[n] f) x‖ ≤
      ‖f‖ * (cumulativeMass h x ^ n / n.factorial) := by
  induction n generalizing x with
  | zero =>
    simpa only [Function.iterate_zero_apply, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one] using f.norm_coe_le_norm x
  | succ n ih =>
    obtain ⟨hmi, hme⟩ := cumulative_mass_pow_integral hc h0 hi x.property n
    change IntegrableOn (fun t => h t * cumulativeMass h t ^ n) (Iic (x : ℝ)) at hmi
    change (∫ t in Iic (x : ℝ), h t * cumulativeMass h t ^ n) =
      cumulativeMass h x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) at hme
    rw [Function.iterate_succ_apply']
    change ‖value c K ((operator hK hi hb : (Iic c →ᵇ ℝ) → (Iic c →ᵇ ℝ))^[n] f) x‖ ≤ _
    rw [value_eq_triangle hz]
    calc
      ‖∫ t in Iic (x : ℝ), K x t *
          extend c ((operator hK hi hb : (Iic c →ᵇ ℝ) → (Iic c →ᵇ ℝ))^[n] f) t‖ ≤
          ∫ t in Iic (x : ℝ), ‖f‖ * (h t * cumulativeMass h t ^ n) / (n.factorial : ℝ) := by
        apply norm_integral_le_of_norm_le ((hmi.const_mul ‖f‖).div_const _)
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        have htc : t ≤ c := ht.trans x.property
        have hft : ‖extend c ((operator hK hi hb :
            (Iic c →ᵇ ℝ) → (Iic c →ᵇ ℝ))^[n] f) t‖ ≤
            ‖f‖ * (cumulativeMass h t ^ n / n.factorial) := by
          simpa only [PrivateVolterraOperator.extend, min_eq_left htc] using ih ⟨t, htc⟩
        rw [norm_mul]
        calc
          ‖K x t‖ * ‖extend c ((operator hK hi hb :
              (Iic c →ᵇ ℝ) → (Iic c →ᵇ ℝ))^[n] f) t‖ ≤
              h t * (‖f‖ * (cumulativeMass h t ^ n / n.factorial)) :=
            mul_le_mul (hb x x.property t htc) hft (norm_nonneg _) (h0 t htc)
          _ = ‖f‖ * (h t * cumulativeMass h t ^ n) / n.factorial := by ring
      _ = ‖f‖ * (cumulativeMass h x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [integral_div, integral_const_mul, hme, Nat.factorial_succ, Nat.cast_mul]
        ring

theorem norm_iterate_le
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (f : Iic c →ᵇ ℝ) (n : ℕ) :
    ‖(operator hK hi hb : (Iic c →ᵇ ℝ) → (Iic c →ᵇ ℝ))^[n] f‖ ≤
      ‖f‖ * (cumulativeMass h c ^ n / n.factorial) := by
  have hpos : 0 ≤ cumulativeMass h c := cumulativeMass_nonneg h0 le_rfl
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg f) (div_nonneg (pow_nonneg hpos n) (Nat.cast_nonneg _)))).2
  intro x
  refine (norm_iterate_apply_le hK hc h0 hi hb hz f n x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (cumulativeMass_nonneg h0 x.property)
    (cumulativeMass_mono hi h0 x.property le_rfl) n

@[expose] noncomputable def solution
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t) : Iic c →ᵇ ℝ :=
  neumannSum (operator hK hi hb) 1

theorem solution_eq_one_add
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0) :
    solution hK hi hb = 1 + operator hK hi hb (solution hK hi hb) :=
  neumannSum_eq_add (operator hK hi hb) (cumulativeMass h c)
    (norm_iterate_le hK hc h0 hi hb hz) 1

theorem solution_unique
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (g : Iic c →ᵇ ℝ) (hg : g = 1 + operator hK hi hb g) :
    g = solution hK hi hb :=
  eq_neumannSum_of_eq_add (operator hK hi hb) (cumulativeMass h c)
    (norm_iterate_le hK hc h0 hi hb hz) 1 g hg

theorem norm_solution_sub_one_le
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (x : Iic c) :
    ‖solution hK hi hb x - 1‖ ≤ Real.exp (cumulativeMass h x) - 1 := by
  apply norm_neumannSum_one_sub_le (operator hK hi hb) (cumulativeMass h c)
    (norm_iterate_le hK hc h0 hi hb hz) (fun x => cumulativeMass h x)
  intro y n
  simpa only [norm_one, one_mul] using norm_iterate_apply_le hK hc h0 hi hb hz 1 n y

theorem norm_solution_sub_one_le_mass
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0)
    (x : Iic c) :
    ‖solution hK hi hb x - 1‖ ≤ cumulativeMass h x * Real.exp (cumulativeMass h x) :=
  (norm_solution_sub_one_le hK hc h0 hi hb hz x).trans
    (exp_sub_one_le_mul_exp (cumulativeMass h x))

theorem solution_tendsto_one
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0) :
    Tendsto (solution hK hi hb)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 1) := by
  have hm : Tendsto (fun x : Iic c => cumulativeMass h x)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 0) :=
    (cumulativeMass_tendsto h).comp tendsto_comap
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun x => norm_nonneg _) (norm_solution_sub_one_le hK hc h0 hi hb hz)
  simpa only [Real.exp_zero, sub_self, Function.comp_apply] using
    ((Real.continuous_exp.tendsto 0).comp hm).sub_const 1

theorem norm_solution_le_exp
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hc : Continuous h) (h0 : ∀ t ≤ c, 0 ≤ h t)
    (hi : IntegrableOn h (Iic c))
    (hb : ∀ x ≤ c, ∀ t ≤ c, ‖K x t‖ ≤ h t)
    (hz : ∀ x ≤ c, ∀ t, x < t → K x t = 0) :
    ‖solution hK hi hb‖ ≤ Real.exp (cumulativeMass h c) := by
  simpa only [solution, norm_one, one_mul] using
    norm_neumannSum_le_exp (operator hK hi hb) (cumulativeMass h c)
      (norm_iterate_le hK hc h0 hi hb hz) (1 : Iic c →ᵇ ℝ)

end GiantVortex.PrivateVolterraFactorial

end
