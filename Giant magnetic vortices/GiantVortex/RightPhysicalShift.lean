module

public import GiantVortex.RightPhysicalBall
import GiantVortex.PhysicalShiftedAmplitudeConvergence
import Mathlib.Tactic.Linarith

/-! The Wronskian limits determine the same shifted amplitudes on every
physical ray. We match the limiting coefficients with the planar chart. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

theorem physical_amplitude_control
    (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ L : Ioi (0 : ℝ) → ℕ, ∀ β ∈ J, ∀ g h : ℝ, limits β g h →
    ∀ n : ℕ, ∀ hn : 2 ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let hnpos := (by decide : 0 < 2).trans_le hn
        let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius hn β.property.1 hU hmin,
          ((radialMagneticRadius_characterization hn β.property.1 hU hmin _).mpr rfl).1⟩
        let Φ := fun y : ℝ => U.1 ((R:ℝ)+y)
        let Γ := fun y : ℝ => (n:ℝ) / ((R:ℝ)+y) * U.2 ((R:ℝ)+y)
        ∀ K : Ioi (0:ℝ), ∀ v : ExteriorC2Space β K, ∀ a c : ℝ,
        ExteriorBesselCoefficients n hnpos R (exteriorMagneticCoefficient n hnpos R a)
          (exteriorScalarCoefficient β R c) v →
        (∀ y : Ici (K:ℝ), fieldG v 0 y = Γ y ∧ fieldH v 0 y = 1 - Φ y) →
        ∀ ε : Ioi (0:ℝ), L ε ≤ n → |a-g| + |c-h| < (ε:ℝ) := by
  obtain ⟨G,H,hp,_,_,hl,h⟩ := RadialExterior.exists_uniform_physical_shifted_amplitude_limits
  obtain ⟨_,_,hε⟩ := h J hJ
  let L := fun ε : Ioi (0:ℝ) => (hε ε ε.property).choose
  refine ⟨L,?_⟩
  intro β hβ g h hg n hn U hU hmin hnpos R Φ Γ K v a c hw hv ε he
  obtain ⟨_,hh⟩ := (hε ε ε.property).choose_spec
  obtain ⟨x,y,_,_,hd,_,hu⟩ := hh β hβ n he U hU hmin
  obtain ⟨hx,hy⟩ := hu K v a c hw hv
  have ht := limits_of_ratios (hp β) (hl β)
  rw [hx,hy,tendsto_nhds_unique ht.1 hg.1,tendsto_nhds_unique ht.2 hg.2] at hd
  exact hd

theorem shift_in_disk {x y : ℝ} (h : |x| + |y| < 1) : (x,y) ∈ disk := by
  change x^2 + y^2 < 1
  have hs := sq_lt_sq' (show -(1:ℝ) < |x| + |y| by
    linarith only [abs_nonneg x,abs_nonneg y]) h
  nlinarith only [hs,mul_nonneg (abs_nonneg x) (abs_nonneg y),sq_abs x,sq_abs y]

end GiantVortex.RightTail
end
