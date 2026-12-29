module

public import GiantVortex.RadialCapAdmissible
public import GiantVortex.RadialSignedVariation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The scalar profile is at most one, by the manuscript's energy-lowering cap. -/

public section
open Set Filter MeasureTheory
namespace GiantVortex.RadialCap

theorem scalar_le_one_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∀ x ∈ Ioi (0 : ℝ), U.1 x ≤ 1 := by
  let V : (ℝ → ℝ) × (ℝ → ℝ) := (fun r => min (U.1 r) 1, U.2)
  have hV : RadialAdmissible n β V := admissible_cap_scalar hβ.le hU
  have hEI := RadialVariation.admissible_energy_integrable hU
  have hVI := RadialVariation.admissible_energy_integrable hV
  have hminV := hmin V hV
  rcases hU with ⟨hφ, _, hlocal, _, _, _, _, _, _, _, _, hP⟩
  rcases hV with ⟨hcap, _, _, _, _, _, _, _, _, _, _, hPV⟩
  let δ : ℝ → ℝ := fun r => β / 2 * r * (1 - U.1 r ^ 2) ^ 2 -
    β / 2 * r * (1 - min (U.1 r) 1 ^ 2) ^ 2
  have hδI : IntegrableOn δ (Ioi 0) := hP.fun_sub hPV
  have hδnonneg : ∀ᵐ r ∂volume.restrict (Ioi 0), 0 ≤ δ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact sub_nonneg.mpr (potential_cap_le hβ.le (le_of_lt hr) (U.1 r))
  have hEnergy : radialEnergy n β V + (∫ r in Ioi (0 : ℝ), δ r) ≤ radialEnergy n β U := by
    rw [radialEnergy, radialEnergy, ← integral_add hVI hδI]
    apply integral_mono_ae (hVI.fun_add hδI) hEI
    filter_upwards [cap_deriv_le_ae_positive (fun a b ha hab => (hlocal a b ha hab).1),
      ae_restrict_mem measurableSet_Ioi] with r hd hr
    have hG := gradient_cap_le (le_of_lt hr) hd
    have hC := coupling_cap_le (n : ℝ) (U.2 r) (U.1 r) (le_of_lt hr)
    dsimp only [V, δ]
    linarith only [hG, hC]
  have hδzero : (∫ r in Ioi (0 : ℝ), δ r) = 0 :=
    le_antisymm (by linarith only [hEnergy, hminV]) (integral_nonneg_of_ae hδnonneg)
  have hδAE : δ =ᵐ[volume.restrict (Ioi 0)] (fun _ => 0) :=
    (integral_eq_zero_iff_of_nonneg_ae hδnonneg hδI).mp hδzero
  have hδCont : ContinuousOn δ (Ioi 0) :=
    ((continuousOn_const.mul continuousOn_id).mul ((continuousOn_const.sub (hφ.pow 2)).pow 2)).sub
      ((continuousOn_const.mul continuousOn_id).mul ((continuousOn_const.sub (hcap.pow 2)).pow 2))
  have hEq := Measure.eqOn_open_of_ae_eq hδAE isOpen_Ioi hδCont continuousOn_const
  intro x hx
  by_contra h
  have hxφ : 1 < U.1 x := lt_of_not_ge h
  have hz := hEq hx
  have hx2 : 1 < U.1 x ^ 2 := one_lt_pow₀ hxφ (by decide : 2 ≠ 0)
  have hp : 0 < β / 2 * x * (1 - U.1 x ^ 2) ^ 2 :=
    mul_pos (mul_pos (div_pos hβ (by norm_num)) hx) (sq_pos_of_ne_zero (by linarith only [hx2]))
  simp only [δ, min_eq_right hxφ.le, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hz
  exact hp.ne' hz

end GiantVortex.RadialCap
end
