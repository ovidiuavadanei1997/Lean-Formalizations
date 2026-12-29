module

public import GiantVortex.RadialUniformBoundaryValues
public import GiantVortex.Frozen.InterfaceRightTailAsymptoticsV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two successive limits for the physical values at a fixed exterior
window, using the canonical interface and its actual leading coefficients. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

private theorem fixed_window_scaled_error {q Y a B : ℝ} (hq : q ≤ 4) (hY : 0 ≤ Y)
    (ha : 0 < a) (hB : a ≤ B) (v w : ℝ) :
    |Real.exp (q * Y) * v - a| ≤ Real.exp (4 * Y) * |v - w| +
      B * |w / (a * Real.exp (-q * Y)) - 1| := by
  have he : Real.exp (q * Y) * v - a =
      Real.exp (q * Y) * (v - w) + a * (w / (a * Real.exp (-q * Y)) - 1) := by
    rw [neg_mul, Real.exp_neg]
    field_simp [ha.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, Real.abs_exp, abs_of_pos ha]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq hY)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hB (abs_nonneg _))

/-- Proposition 7.1 supplies the same positive amplitudes as the iterated
limit of the weighted physical values. The large-degree threshold can depend
on the chosen window, but precedes the coupling and every full minimizer. -/
theorem exists_uniform_physical_window_limits :
    ∃ G H : Ioo (0 : ℝ) 4 → ℝ,
      (∀ β, 0 < G β ∧ 0 < H β) ∧ Continuous G ∧ Continuous H ∧
      (∀ β, Tendsto (fun y : ℝ => (interfaceOrbit β).2 y /
          (G β * Real.exp (-Real.sqrt 2 * y))) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun y : ℝ => (1 - (interfaceOrbit β).1 y) /
          (H β * Real.exp (-Real.sqrt (2 * (β : ℝ)) * y))) atTop (𝓝 (1 : ℝ))) ∧
      ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → ∀ ε : ℝ, 0 < ε →
        ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
          ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β : Ioo (0 : ℝ) 4, β ∈ J →
          ∀ n : ℕ, ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            |Real.exp (Real.sqrt 2 * Y) * ((n : ℝ) / (R + Y) * U.2 (R + Y)) - G β| +
            |Real.exp (Real.sqrt (2 * (β : ℝ)) * Y) * (1 - U.1 (R + Y)) - H β| < ε := by
  obtain ⟨G, H, hpos, hG, hH, hlim, htail⟩ := interface_right_tail_asymptotics
  refine ⟨G, H, hpos, hG, hH, ?_, ?_⟩
  · intro β
    simpa only [iteratedDeriv_zero, pow_zero, one_mul] using hlim β 0
  intro J hJ ε hε
  obtain ⟨B, hB⟩ := hJ.exists_bound_of_continuousOn (hG.add hH).continuousOn
  obtain ⟨δ, hδ, hbounds⟩ := htail J hJ.closure
  obtain ⟨C, T, _, hC⟩ := hbounds 0
  have ht : Tendsto (fun Y : ℝ => B * C * Real.exp (-δ * Y)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (B * C)
  have he2 := half_pos hε
  obtain ⟨L, hL⟩ := eventually_atTop.mp (ht.eventually_lt_const he2)
  refine ⟨max 1 (max T L), le_max_left _ _, ?_⟩
  intro Y hY
  have hY0 : 0 ≤ Y := zero_le_one.trans ((le_max_left _ _).trans hY)
  have hTY : T ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hLY : L ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hY)
  obtain ⟨N, hN, hvalues⟩ := RadialCompactness.exists_uniform_boundary_value_cutoff
    J hJ Y hY0 (ε / 2 / Real.exp (4 * Y)) (div_pos he2 (Real.exp_pos _))
  refine ⟨N, hN, ?_⟩
  intro β hβ n hn U hU hmin R
  let g := (n : ℝ) / (R + Y) * U.2 (R + Y)
  let h := 1 - U.1 (R + Y)
  let g₀ := (interfaceOrbit β).2 Y
  let h₀ := 1 - (interfaceOrbit β).1 Y
  let μ := Real.sqrt (2 * (β : ℝ))
  have hclose := hvalues ⟨β, hβ⟩ n hn U hU hmin Y ⟨neg_le_self hY0, le_rfl⟩
  change |U.1 (R + Y) - (interfaceOrbit β).1 Y| + |g - g₀| < ε / 2 / Real.exp (4 * Y)
    at hclose
  have hfixed : Real.exp (4 * Y) * (|g - g₀| + |h - h₀|) < ε / 2 := by
    rw [mul_comm, ← lt_div_iff₀ (Real.exp_pos _), add_comm,
      show h - h₀ = -(U.1 (R + Y) - (interfaceOrbit β).1 Y) by dsimp only [h, h₀]; ring,
      abs_neg]
    exact hclose
  have hsum : G β + H β ≤ B := by
    simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (add_pos (hpos β).1 (hpos β).2)]
      using hB β hβ
  have hBG : G β ≤ B := (le_add_of_nonneg_right (hpos β).2.le).trans hsum
  have hBH : H β ≤ B := (le_add_of_nonneg_left (hpos β).1.le).trans hsum
  have hB0 : 0 ≤ B := (hpos β).1.le.trans hBG
  have hrel := hC β hβ 0 le_rfl Y hTY
  simp only [iteratedDeriv_zero] at hrel
  have hfar := mul_le_mul_of_nonneg_left hrel hB0
  rw [← mul_assoc] at hfar
  have hsmall := hfar.trans_lt (hL Y hLY)
  have hm : Real.sqrt (2 : ℝ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hμ : μ ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  refine (add_le_add (fixed_window_scaled_error hm hY0 (hpos β).1 hBG g g₀)
    (fixed_window_scaled_error hμ hY0 (hpos β).2 hBH h h₀)).trans_lt ?_
  dsimp only [g₀, h₀, μ] at *
  linarith only [hfixed, hsmall]

end GiantVortex.RadialExterior
end
