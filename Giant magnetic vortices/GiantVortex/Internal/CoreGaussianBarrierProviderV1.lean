module

public import GiantVortex.RadialUniformBoundedCoreGaussian
public import GiantVortex.SublinearGaussianWindows
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The joint moving-window Gaussian and all-power endpoint estimate of Lemma 4.2. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.Internal

theorem core_gaussian_barrier_v1 :
    ∀ J : Set (Ioi (0 : ℝ)), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∃ D : Ioi (0 : ℝ) → ℝ, (∀ A, 0 < D A) ∧
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        (∀ η ∈ Icc L₀ (R ^ (α : ℝ)),
          U.1 (R - η) ≤ C * Real.exp (-c * η ^ 2)) ∧
        (∀ A : Ioi (0 : ℝ),
          U.1 (R - R ^ (α : ℝ)) ≤ D A * R ^ (-(A : ℝ))) := by
  intro J hJ _hJord
  obtain ⟨b, hb, hβb⟩ := hJ.exists_forall_le' continuous_subtype_val.continuousOn
    (fun β _ => β.property)
  obtain ⟨B0, hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ β ∈ J, (β : ℝ) ≤ B := by
    intro β hβ
    exact (hB0 ⟨β, hβ, rfl⟩).trans (le_max_right _ _)
  obtain ⟨A, hA, c0, hc0, L, hL, N0, hN0, hGauss⟩ :=
    RadialCore.exists_uniform_weighted_core_gaussian_le b hb B hB
  obtain ⟨cR, hcR, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  let c : ℝ := c0 / 2
  have hc : 0 < c := half_pos hc0
  let C : ℝ := Real.sqrt (2 * A)
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (by norm_num) hA)
  let D : Ioi (0 : ℝ) → ℝ := fun p => C * Real.exp ((p : ℝ) ^ 2 / (4 * c))
  refine ⟨L, hL, c, hc, C, hC, D, (fun p => mul_pos hC (Real.exp_pos _)), ?_⟩
  intro α
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (RadialCore.eventually_sublinear_window (α : ℝ) L α.property.1 α.property.2)
  let T0 : ℝ := max 2 T
  have hT0 : 0 < T0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (T0 ^ 2 / cR)
  refine ⟨max N0 N1, hN0.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hN0.trans hn0
  let R := radialMagneticRadius hn2 β.property hU hmin
  have hR := (radialMagneticRadius_characterization hn2 β.property hU hmin R).mpr rfl
  have hscale := hlower n hn2 β β.property (hβB β hβ) U hU hmin R hR.1 hR.2
  have hnlarge : T0 ^ 2 / cR ≤ (n : ℝ) :=
    hN1.trans (by exact_mod_cast (le_max_right N0 N1).trans hn)
  have hprod := (div_le_iff₀ hcR).mp hnlarge
  have hTR : T0 ≤ R := (sq_le_sq₀ hT0.le hR.1.le).mp (by
    nlinarith only [hprod, hscale])
  obtain ⟨_hR2, hhalf, hLα, hlog⟩ := hT R ((le_max_right 2 T).trans hTR)
  suffices hwindow : ∀ η ∈ Icc L (R ^ (α : ℝ)),
      U.1 (R - η) ≤ C * Real.exp (-c * η ^ 2) by
    refine ⟨hwindow, ?_⟩
    intro p
    exact (hwindow (R ^ (α : ℝ)) ⟨hLα, le_rfl⟩).trans
      (RadialCore.gaussian_le_rpow_neg hR.1 p.property.le hC.le hc hlog)
  intro η hη
  have hu : 0 < R - η := by linarith only [hR.1, hη.2, hhalf]
  have hfar : L ≤ R - (R - η) := by linarith only [hη.1]
  have hweighted := hGauss n hn0 β (hβb β hβ) (hβB β hβ) U hU hmin R hR.1 hR.2
    (R - η) hu hfar
  apply RadialCore.gaussian_of_weighted_square (c := c0) hR.1 hA.le
    (hU.2.2.2.1 (R - η) hu).1 (hη.2.trans hhalf)
  simpa only [show R - (R - η) = η by ring] using hweighted

end GiantVortex.Internal
end
