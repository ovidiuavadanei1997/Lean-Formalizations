module

public import GiantVortex.RadialMagneticExteriorDecay
import GiantVortex.RadialScalarMonotonicityOfMinimum
import Mathlib.Tactic.FieldSimp

/-! A forced scalar exterior supersolution, with an explicit positive rate.
The entry and magnetic bounds here are ordinary hypotheses; the actual
uniform entry is produced separately from boundary convergence. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialExterior

theorem scalar_exponential_bound_of_entry {n : ℕ} {β b ρ A rate : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hb : 0 < b) (hbβ : b ≤ β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hρ : 0 < ρ) (hentry : 1 / 2 ≤ U.1 ρ) (hA : 0 ≤ A)
    (hrate : 0 < rate) (hrate1 : rate ≤ 1) (hrate2 : rate ^ 2 ≤ b / 4)
    (hmag : ∀ u ∈ Ici ρ, (n : ℝ) / u * U.2 u ≤
      A * Real.exp (-(1 / 2 : ℝ) * (u - ρ))) :
    ∀ u ∈ Ici ρ, 0 ≤ 1 - U.1 u ∧
      1 - U.1 u ≤ (1 + 2 * A ^ 2 / b) * Real.exp (-rate * (u - ρ)) := by
  have hβ : 0 < β := hb.trans_le hbβ
  obtain ⟨hφ, _ha, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  let Γ : ℝ → ℝ := fun u => (n : ℝ) / u * U.2 u
  have hφlo : ∀ u ∈ Ici ρ, 1 / 2 ≤ U.1 u := fun u hu =>
    hentry.trans ((RadialScalarTurn.scalar_monotone_of_minimum hn hβ hU hmin)
      hρ (hρ.trans_le hu) hu)
  have hφhi : ∀ u ∈ Ici ρ, U.1 u ≤ 1 := fun u hu =>
    RadialCap.scalar_le_one_of_minimum hβ hU hmin u (hρ.trans_le hu)
  have hB : 1 ≤ 1 + 2 * A ^ 2 / b := le_add_of_nonneg_right (by positivity)
  have hBA : A ^ 2 ≤ b / 2 * (1 + 2 * A ^ 2 / b) := by
    field_simp
    nlinarith only [hb]
  have hbound := scalar_exponential_supersolution (f := fun u => 1 - U.1 u)
    (p := fun u => u⁻¹) (V := fun u => β * U.1 u * (1 + U.1 u))
    (g := fun u => Γ u ^ 2 * U.1 u) (A := 1 + 2 * A ^ 2 / b)
    hρ hrate (contDiffOn_const.sub hφ)
    (by simpa only [sub_self] using hU.2.2.2.2.2.2.1.const_sub 1)
    (by have hh := hφlo ρ le_rfl; linarith only [hh, hB])
    (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
  · exact fun u hu => ⟨sub_nonneg.mpr (hφhi u hu), hbound u hu⟩
  · have hh := hφlo u hu.le
    exact mul_pos (mul_pos hβ (by linarith only [hh])) (by linarith only [hh])
  · have hdneg : deriv (fun x => -deriv U.1 x) u = -deriv (deriv U.1) u := deriv.neg
    rw [deriv_const_sub', hdneg]
    have hh := (heq u (hρ.trans hu)).1
    have hg : Γ u ^ 2 = (n : ℝ) ^ 2 / u ^ 2 * U.2 u ^ 2 := by
      dsimp only [Γ]
      ring
    rw [hg]
    nlinarith only [hh]
  · have hlo := hφlo u hu.le
    have hhi := hφhi u hu.le
    have hp : 0 ≤ U.1 u := by linarith only [hlo]
    have hprod : 3 / 4 ≤ U.1 u * (1 + U.1 u) := by
      nlinarith only [hlo, sq_nonneg (U.1 u - 1 / 2)]
    have hV : 3 * b / 4 ≤ β * U.1 u * (1 + U.1 u) := by
      have hh := mul_le_mul_of_nonneg_right hbβ (show 0 ≤ U.1 u * (1 + U.1 u) by positivity)
      have hh' := mul_le_mul_of_nonneg_left hprod hb.le
      nlinarith only [hh, hh']
    have hmargin : b / 2 ≤ β * U.1 u * (1 + U.1 u) + u⁻¹ * rate - rate ^ 2 := by
      have hh : 0 ≤ u⁻¹ * rate := mul_nonneg (inv_nonneg.mpr (hρ.trans hu).le) hrate.le
      linarith only [hV, hrate2, hh]
    have hΓ0 : 0 ≤ Γ u := mul_nonneg (div_nonneg (Nat.cast_nonneg n) (hρ.trans hu).le)
      (hU.2.2.2.1 u (hρ.trans hu)).2
    have hΓsq := sq_le_sq₀ hΓ0 (mul_nonneg hA (Real.exp_pos _).le) |>.mpr (hmag u hu.le)
    have hexpsq : (A * Real.exp (-(1 / 2 : ℝ) * (u - ρ))) ^ 2 =
        A ^ 2 * Real.exp (-(u - ρ)) := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    rw [hexpsq] at hΓsq
    have hexp : Real.exp (-(u - ρ)) ≤ Real.exp (-rate * (u - ρ)) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg (mul_le_of_le_one_left (sub_nonneg.mpr hu.le) hrate1)
    calc
      Γ u ^ 2 * U.1 u ≤ Γ u ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hhi
      _ ≤ A ^ 2 * Real.exp (-(u - ρ)) := hΓsq
      _ ≤ (b / 2 * (1 + 2 * A ^ 2 / b)) * Real.exp (-rate * (u - ρ)) :=
        mul_le_mul hBA hexp (Real.exp_pos _).le (by positivity)
      _ = b / 2 * ((1 + 2 * A ^ 2 / b) * Real.exp (-rate * (u - ρ))) := by ring
      _ ≤ (β * U.1 u * (1 + U.1 u) + u⁻¹ * rate - rate ^ 2) *
          ((1 + 2 * A ^ 2 / b) * Real.exp (-rate * (u - ρ))) :=
        mul_le_mul_of_nonneg_right hmargin (by positivity)

end GiantVortex.RadialExterior
end
