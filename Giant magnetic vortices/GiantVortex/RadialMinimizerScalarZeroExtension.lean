module

public import GiantVortex.RadialMinimizerOriginL2
public import GiantVortex.ReflectedZeroExtensionH2
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1

/-! The actual scalar minimizer has the full weak H² zero extension for every degree at least two. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem scalar_zero_extension_intervalH2_of_minimum {n : ℕ} {β : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hn : 2 ≤ n) (hβ : 0 < β)
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    let R := radialMagneticRadius hn hβ hU hmin
    ∀ M : ℝ, 0 < M → ∃ z : IntervalH2 ℝ 0 M,
      (z.val 0 =ᵐ[volume.restrict (Icc 0 M)] fun η => if η < R then U.1 (R - η) else 0) ∧
      (z.val 1 =ᵐ[volume.restrict (Icc 0 M)] fun η => if η < R then -deriv U.1 (R - η) else 0) ∧
      (z.val 2 =ᵐ[volume.restrict (Icc 0 M)] fun η => if η < R then deriv (deriv U.1) (R - η) else 0) := by
  intro R M hM
  have hR : 0 < R := ((radialMagneticRadius_characterization hn hβ hU hmin R).mpr rfl).1
  obtain ⟨hz₀, hz₁, hLp⟩ := scalar_origin_traces_and_memLp_of_minimum hn hβ hU hmin
  obtain ⟨hφ, _⟩ := RadialVariation.scalar_regularity_of_minimum hU hmin
  exact IntervalH2Analysis.exists_intervalH2_reflected_zero_extension hR hM
    (hLp R hR).1 (hLp R hR).2.1 (hLp R hR).2.2 hz₀ hz₁
    (fun x hx => ((hφ.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt)
    (fun x hx => ((hφ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt)

end GiantVortex.RadialOrigin
end
