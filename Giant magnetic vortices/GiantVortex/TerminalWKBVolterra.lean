module

public import GiantVortex.TerminalWKBKernel
public import GiantVortex.PrivateVolterraFactorial

/-! A normalized terminal Volterra solution on the full half-line. The
coefficient is a literal weighted residual; no finite-radius data occur. -/

public section
open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.TerminalWKB
open PrivateVolterraOperator PrivateVolterraFactorial

@[expose] noncomputable def reflectedDensity (p E : ℝ → ℝ) (t : ℝ) : ℝ :=
  |E (-t)| / (2 * p (-t))

theorem continuous_reflectedDensity {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, p s ≠ 0) (hE : Continuous E) : Continuous (reflectedDensity p E) := by
  exact (hE.comp continuous_neg).abs.div
    (continuous_const.mul (hp.comp continuous_neg))
    (fun t => mul_ne_zero (ne_of_gt zero_lt_two) (hp0 (-t)))

theorem exists_unique_reflected_solution {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L))) :
    let op := operator (continuous_reflectedKernel hp (fun s => (hp0 s).ne') hE L) hi
      (fun x _ t _ => (Real.norm_eq_abs _).trans_le (abs_reflectedKernel_le (hp0 (-t))))
    ∃ w : Iic (-L) →ᵇ ℝ,
      w = 1 + op w ∧
      (∀ v : Iic (-L) →ᵇ ℝ, v = 1 + op v → v = w) ∧
      Tendsto w (comap (fun x : Iic (-L) => (x : ℝ)) atBot) (𝓝 1) ∧
      ‖w‖ ≤ Real.exp (cumulativeMass (reflectedDensity p E) (-L)) ∧
      (∀ x : Iic (-L), ‖w x - 1‖ ≤
        cumulativeMass (reflectedDensity p E) x *
          Real.exp (cumulativeMass (reflectedDensity p E) x)) := by
  exact
    let hK := continuous_reflectedKernel hp (fun s => (hp0 s).ne') hE L
    let hc := continuous_reflectedDensity hp (fun s => (hp0 s).ne') hE
    let h0 : ∀ t ≤ -L, 0 ≤ reflectedDensity p E t :=
      fun t _ => div_nonneg (abs_nonneg _) (mul_pos zero_lt_two (hp0 (-t))).le
    let hb : ∀ x ≤ -L, ∀ t ≤ -L, ‖reflectedKernel p E L x t‖ ≤ reflectedDensity p E t :=
      fun x _ t _ => (Real.norm_eq_abs _).trans_le (abs_reflectedKernel_le (hp0 (-t)))
    let hz : ∀ x ≤ -L, ∀ t, x < t → reflectedKernel p E L x t = 0 :=
      fun x _ t hxt => reflectedKernel_eq_zero hp (fun s => (hp0 s).le) L hxt
    ⟨solution hK hi hb,
      solution_eq_one_add hK hc h0 hi hb hz,
      fun v hv => solution_unique hK hc h0 hi hb hz v hv,
      solution_tendsto_one hK hc h0 hi hb hz,
      norm_solution_le_exp hK hc h0 hi hb hz,
      norm_solution_sub_one_le_mass hK hc h0 hi hb hz⟩

theorem reflected_fixedPoint_eq_integral {p E : ℝ → ℝ} (hp : Continuous p)
    (hp0 : ∀ s, 0 < p s) (hE : Continuous E) (L : ℝ)
    (hi : IntegrableOn (reflectedDensity p E) (Iic (-L)))
    (w : Iic (-L) →ᵇ ℝ)
    (hw : w = 1 + operator
      (continuous_reflectedKernel hp (fun s => (hp0 s).ne') hE L) hi
      (fun x _ t _ => (Real.norm_eq_abs _).trans_le (abs_reflectedKernel_le (hp0 (-t)))) w)
    (x : Iic (-L)) :
    w x = 1 + ∫ t in Iic (x : ℝ), reflectedKernel p E L x t * extend (-L) w t := by
  exact (show w x = 1 + value (-L) (reflectedKernel p E L) w x from
    congrArg (fun v : Iic (-L) →ᵇ ℝ => v x) hw).trans
    (congrArg (fun z : ℝ => 1 + z) (value_eq_triangle
      (fun y _ t hyt => reflectedKernel_eq_zero hp (fun s => (hp0 s).le) L hyt) w x))

end GiantVortex.TerminalWKB
end
