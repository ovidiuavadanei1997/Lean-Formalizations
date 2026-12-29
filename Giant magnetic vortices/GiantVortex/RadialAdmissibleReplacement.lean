module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.PositiveRayCompactReplacement
public import GiantVortex.RadialCompactIntegrability

/-! Compact replacement preserves the complete radial admissible class.
All endpoint limits and all global energy integrabilities are conclusions. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialVariation

theorem admissible_of_compact_replacement {n : ℕ} {β A B : ℝ}
    {U V : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U)
    (hA : 0 < A) (hAB : A ≤ B)
    (hVφ : ContinuousOn V.1 (Ioi 0)) (hVa : ContinuousOn V.2 (Ioi 0))
    (hVlocal : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval V.1 a b ∧ AbsolutelyContinuousOnInterval V.2 a b ∧
      MemLp V.1 2 (volume.restrict (Icc a b)) ∧
      MemLp (deriv V.1) 2 (volume.restrict (Icc a b)) ∧
      MemLp V.2 2 (volume.restrict (Icc a b)) ∧
      MemLp (deriv V.2) 2 (volume.restrict (Icc a b)))
    (hVnonneg : ∀ r : ℝ, 0 < r → 0 ≤ V.1 r ∧ 0 ≤ V.2 r)
    (heφ : EqOn U.1 V.1 (Ioi 0 \ Icc A B))
    (hea : EqOn U.2 V.2 (Ioi 0 \ Icc A B)) : RadialAdmissible n β V := by
  rcases hU with ⟨_, _, _, _, hφ0, ha0, hφInf, haInf, hMag, hGrad, hCoupling, hPotential⟩
  have hcompact := compact_energy_integrabilities (n : ℝ) β hA
    (hVφ.mono (fun _ hx => lt_of_lt_of_le hA hx.1))
    (hVa.mono (fun _ hx => lt_of_lt_of_le hA hx.1))
    (hVlocal A B hA hAB).2.2.2.1 (hVlocal A B hA hAB).2.2.2.2.2
  refine ⟨hVφ, hVa, hVlocal, hVnonneg,
    Tendsto.congr' (eventuallyEq_at_zero_of_eqOn_outside hA heφ) hφ0,
    Tendsto.congr' (eventuallyEq_at_zero_of_eqOn_outside hA hea) ha0,
    Tendsto.congr' (eventuallyEq_atTop_of_eqOn_outside heφ) hφInf,
    Tendsto.congr' (eventuallyEq_atTop_of_eqOn_outside hea) haInf,
    integrableOn_of_eqOn_outside hMag hcompact.1 ?_,
    integrableOn_of_eqOn_outside hGrad hcompact.2.1 ?_,
    integrableOn_of_eqOn_outside hCoupling hcompact.2.2.1 ?_,
    integrableOn_of_eqOn_outside hPotential hcompact.2.2.2 ?_⟩
  · exact fun r hr => congrArg (fun z : ℝ => (n : ℝ) ^ 2 / (2 * r) * z ^ 2)
      (deriv_eq_of_eqOn_outside hea hr)
  · exact fun r hr => congrArg (fun z : ℝ => r * z ^ 2)
      (deriv_eq_of_eqOn_outside heφ hr)
  · intro r hr
    simp only [heφ hr, hea hr]
  · exact fun r hr => congrArg (fun z : ℝ => β / 2 * r * (1 - z ^ 2) ^ 2) (heφ hr)

end GiantVortex.RadialVariation
end
