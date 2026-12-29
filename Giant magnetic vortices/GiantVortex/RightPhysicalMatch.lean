module

public import GiantVortex.RightPhysicalShift
import GiantVortex.RightVortexTrace
import GiantVortex.RightVortexVolterra
import GiantVortex.ExteriorShiftedCoefficientUniqueness

/-! Identification on the closed ray by uniqueness in the chart ball.
The error thresholds apply to the very coefficients of this fixed point. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

open RadialExterior

theorem physical_trace_at_shift (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ Y : Ioi (0 : ℝ), ∃ D : ℝ, ∃ N : ℕ, ∃ hN : 2 ≤ N, ∃ L : Ioi (0:ℝ) → ℕ,
    ∀ K : Ioi (0 : ℝ), (Y:ℝ) ≤ (K:ℝ) →
    ∀ (β : Ioo (0:ℝ) 4), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let hnpos := (by decide : 0 < 2).trans_le (hN.trans hn)
        let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius (hN.trans hn) β.property.1 hU hmin,
          ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1⟩
        let Φ := fun y : ℝ => U.1 ((R:ℝ)+y)
        let Γ := fun y : ℝ => (n:ℝ) / ((R:ℝ)+y) * U.2 ((R:ℝ)+y)
        ∀ G H b : ℝ, limits β G H → D ≤ b → ∀ F, chartOn β K (some R) (G,H) b F →
          ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
            (∀ ε : Ioi (0 : ℝ), L ε ≤ n → |a-G| + |c-H| < (ε:ℝ)) ∧
            let z := (a-G,c-H)
            z ∈ disk ∧ ExteriorBesselCoefficients n hnpos R (exteriorMagneticCoefficient n hnpos R a)
              (exteriorScalarCoefficient β R c) (F z) ∧
            (∀ y : Ici (K:ℝ), fieldG (F z) 0 y = Γ y ∧ fieldH (F z) 0 y = 1 - Φ y) ∧
            ![Φ K, Γ K, deriv Φ K, deriv Γ K] = traceMap F z := by
  obtain ⟨Y,N₁,hN,D,_,hphys⟩ := physical_tail_in_ball J hJ
  obtain ⟨L,hl⟩ := physical_amplitude_control J hJ
  let e : Ioi (0:ℝ) := ⟨1,zero_lt_one⟩
  refine ⟨Y,D,max N₁ (L e),hN.trans (le_max_left _ _),L,?_⟩
  intro K hK β hβ n hn U hU hmin hnpos R Φ Γ G H b hg hb F hf
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨a,c,v,ha,hc,hv,he,hw,hy⟩ := hphys K hK β hβ n hn₁ U hU hmin
  have hd := hl β hβ G H hg n (hN.trans hn₁) U hU hmin K v a c hw hy
  let z := (a-G,c-H)
  have hz : z ∈ disk := shift_in_disk (hd e hn₂)
  have hsol : volterra (some (R:ℝ)) ((G,H) + z) v v := by
    rw [show (G,H) + z = (a,c) from Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)]
    exact volterra_of_exterior he
  have heq : v = F z := (hf.2.2 z hz).2.2 v (hv.trans hb) hsol
  have ht := cauchyTrace_of_minimum (β := β) (v := v) (hN.trans hn₁) hU hmin hy
  refine ⟨a,c,(exteriorMagneticCoefficient_pos_iff n hnpos R a).mp ha,
    (exteriorScalarCoefficient_pos_iff β R c).mp hc,hd,hz,?_⟩
  change ExteriorBesselCoefficients n hnpos R _ _ (F z) ∧
    (∀ y : Ici (K:ℝ), fieldG (F z) 0 y = Γ y ∧ fieldH (F z) 0 y = 1 - Φ y) ∧
    ![Φ K, Γ K, deriv Φ K, deriv Γ K] = cauchyTrace (F z)
  rw [← heq]
  exact ⟨hw,hy,ht.symm⟩

end GiantVortex.RightTail
end
