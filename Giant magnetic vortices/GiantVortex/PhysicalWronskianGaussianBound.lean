module

public import GiantVortex.PhysicalScalarTailForcing
public import GiantVortex.PhysicalWronskianOrigin
public import GiantVortex.PhysicalWronskianEquation
public import GiantVortex.EndpointGaussianIntegralBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical Wronskian integral under the previously established regular-origin Gaussian ratio. -/

public section
open Set Filter Asymptotics MeasureTheory
open scoped Topology
namespace GiantVortex.RadialCore

theorem physical_wronskian_bound_of_gaussian_ratio
    {n : ℕ} {β R t δ α c : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 6 ≤ n) (hβ : 0 < β) (hβ4 : β ≤ 4)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (hR : 2 ≤ R) (hscale : (n : ℝ) ≤ 2 * R ^ 2)
    (hE : (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4))
    (ht : 1 ≤ t) (hT : 1 ≤ R - t) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hsmall : ∀ r ∈ Ioc 0 t, |U.1 r| ≤ δ) :
    let b := RadialFrobenius.branch n (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4)
      ((n : ℝ) ^ 2 / (4 * R ^ 4))
    let d : ℝ → ℝ := fun r => b r / c
    0 < d t →
    (∀ r ∈ Ioc 0 t, 0 ≤ d r ∧
      d r / d t ≤ Real.exp (-α * ((R - r) ^ 2 - (R - t) ^ 2))) →
    |(deriv (fun s => Real.sqrt s * U.1 s) t * b t -
      (Real.sqrt t * U.1 t) * deriv b t) / c| ≤
        (16 * R ^ 9 * δ ^ 2) * d t / α := by
  intro b d hdpos hratio
  obtain ⟨hφ, ha, _⟩ := RadialVariation.classical_equations_of_minimum (by omega) hU hmin
  let γ₀ : ℝ → ℝ := fun r => (n : ℝ) / r - n * r / R ^ 2
  let H : ℝ → ℝ := fun r => (n : ℝ) / r * U.2 r - γ₀ r
  let ψ : ℝ → ℝ := fun r => Real.sqrt r * U.1 r
  let F : ℝ → ℝ := fun r => (2 * γ₀ r * H r + H r ^ 2 + β * U.1 r ^ 2) * ψ r
  have hF : ∀ r ∈ Ioc 0 t, |F r| ≤ 16 * R ^ 9 * δ ^ 2 :=
    fun r hr => physical_scalar_forcing_abs_le hn hβ hβ4 hU hmin hR hscale hE ht
      (by linarith only [hT]) hδ hδ1 hsmall hr
  have hγc : ContinuousOn γ₀ (Ioi 0) :=
    (continuousOn_const.div continuousOn_id (fun r hr => hr.ne')).sub
      ((continuousOn_const.mul continuousOn_id).div_const (R ^ 2))
  have hHc : ContinuousOn H (Ioi 0) :=
    ((continuousOn_const.div continuousOn_id (fun r hr => hr.ne')).mul ha.continuousOn).sub hγc
  have hFc : ContinuousOn F (Ioi 0) :=
    ((((continuousOn_const.mul hγc).mul hHc).add (hHc.pow 2)).add
      (continuousOn_const.mul (hφ.continuousOn.pow 2))).mul
        (Real.continuous_sqrt.continuousOn.mul hφ.continuousOn)
  have hdc : ContinuousOn d (Ioi 0) :=
    (RadialFrobenius.branch_contDiffOn n _ _).continuousOn.div_const c
  have hM : 0 ≤ 16 * R ^ 9 * δ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans hR) 9))
      (sq_nonneg δ)
  have hbound : ∀ r ∈ Ioc 0 t, |F r * d r| ≤
      (16 * R ^ 9 * δ ^ 2 * d t) * Real.exp (-α * ((R - r) ^ 2 - (R - t) ^ 2)) := by
    intro r hr
    rw [abs_mul, abs_of_nonneg (hratio r hr).1]
    exact (mul_le_mul (hF r hr) ((div_le_iff₀ hdpos).mp (hratio r hr).2)
      (hratio r hr).1 hM).trans_eq (by ring)
  have hInt := radial_gaussian_dominated_integral hα (zero_lt_one.trans_le ht) hT
    (mul_nonneg hM hdpos.le) ((hFc.mul hdc).mono Ioc_subset_Ioi_self) hbound
  have hzero : Tendsto (fun r => (deriv ψ r * b r - ψ r * deriv b r) / c)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using
      (langer_branch_wronskian_tendsto_zero_of_minimum hn hβ hβ4 hU hmin hR hE
        (-((n : ℝ) ^ 2 / (2 * R ^ 2)) - β / 4) ((n : ℝ) ^ 2 / (4 * R ^ 4))).div_const c
  have hd : ∀ r ∈ Ioc 0 t,
      HasDerivAt (fun s => (deriv ψ s * b s - ψ s * deriv b s) / c) (F r * d r) r := by
    intro r hr
    apply ((physical_wronskian_hasDerivAt_of_minimum (by omega) hU hmin
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hR).ne' hr.1).div_const c).congr_deriv
    exact mul_div_assoc (F r) (b r) c
  have hFTC := RadialOrigin.integral_zero_to_of_hasDerivAt (zero_lt_one.trans_le ht) hd hInt.1 hzero
  simpa only [Pi.mul_apply, hFTC, sub_zero] using hInt.2

end GiantVortex.RadialCore
end
