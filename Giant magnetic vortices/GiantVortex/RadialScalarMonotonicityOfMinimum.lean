module

public import GiantVortex.RadialScalarMonotonicity
public import GiantVortex.RadialMagneticMonotonicity
public import GiantVortex.RadialScalarCapBound
import Mathlib.Tactic.Ring

/-! Scalar monotonicity for the literal full-class radial minimizers.
This ordinary helper follows the source first-turn/decreasing-Q argument. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialScalarTurn

/-- Scalar derivative nonnegativity follows from full radial minimality, with
no extra regularity, sign, monotonicity, or asymptotic hypotheses. -/
theorem scalar_deriv_nonneg_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∀ r ∈ Ioi (0 : ℝ), 0 ≤ deriv U.1 r := by
  obtain ⟨hφ, _, heqs⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hmag : AntitoneOn U.2 (Ioi 0) := (RadialMagnetic.magnetic_monotonicity_of_minimum hn hU hmin).2.2.1
  rcases hU with ⟨_, _, _, hnonneg, horigin, _, hinfinity, _⟩
  have hg : AntitoneOn (fun r => (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2) (Ioi 0) :=
    fun x hx y hy hxy => mul_le_mul
      (div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) (sq_pos_of_pos hx) ((sq_le_sq₀ hx.le hy.le).mpr hxy))
      ((sq_le_sq₀ (hnonneg y hy).2 (hnonneg x hx).2).mpr (hmag hx hy hxy))
      (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  apply deriv_nonneg_of_radial_equation hφ (fun r hr => (hnonneg r hr).1) hcap horigin hinfinity hβ.le hg
  intro r hr
  calc
    deriv (deriv U.1) r + r⁻¹ * deriv U.1 r =
        (n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 * U.1 r + β * U.1 r * (U.1 r ^ 2 - 1) := (heqs r hr).1
    _ = ((n : ℝ) ^ 2 / r ^ 2 * U.2 r ^ 2 + β * (U.1 r ^ 2 - 1)) * U.1 r := by ring

/-- Every full radial minimizer has a nondecreasing scalar profile. -/
theorem scalar_monotone_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 1 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    MonotoneOn U.1 (Ioi 0) := by
  have hφ := (RadialVariation.scalar_regularity_of_minimum hU hmin).1
  exact monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) hU.1
    ((hφ.differentiableOn (by norm_num)).mono interior_subset)
    (fun r hr => scalar_deriv_nonneg_of_minimum hn hβ hU hmin r (interior_subset hr))

end GiantVortex.RadialScalarTurn
end
