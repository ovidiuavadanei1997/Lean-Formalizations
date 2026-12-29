module

public import GiantVortex.InterfaceWindowFrames
public import GiantVortex.IntervalJacobiKernel

/-! Actual endpoint-set membership supplies the global witnesses in the printed kernel argument. -/

noncomputable section
public section
open Set
namespace GiantVortex.InterfaceWindow
open IntervalH2Analysis InterfacePotential IntervalJacobi
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A weak homogeneous field with both actual admissible traces vanishes on the whole window. -/
theorem eq_zero_of_admissible_traces {K : ℝ} (hab : -K < K) (β : Ioo (0 : ℝ) 4)
    (u : IntervalH2 E (-K) K) (hAu : secondOrderOperator hab (window β (-K) K) u = 0)
    (hL : euclideanTrace hab ⟨-K, le_rfl, hab.le⟩ u ∈ euclideanLeft β K)
    (hR : euclideanTrace hab ⟨K, hab.le, le_rfl⟩ u ∈ euclideanRight β K) : u = 0 := by
  obtain ⟨zL, ⟨U, hU, hleft, hmag, hmag', hzL⟩, heL⟩ := hL
  obtain ⟨zR, ⟨W, hW, hright, hright', hzR⟩, heR⟩ := hR
  apply eq_zero_of_admissible_extensions hab β u hAu U W hU hW hleft ⟨hmag, hmag'⟩ ⟨hright, hright'⟩
  · apply WithLp.toLp_injective
    exact (state_eq_trace hab u ⟨-K, le_rfl, hab.le⟩).trans
      (heL.symm.trans (congrArg (WithLp.toLp 2) hzL))
  · apply WithLp.toLp_injective
    exact (state_eq_trace hab u ⟨K, hab.le, le_rfl⟩).trans
      (heR.symm.trans (congrArg (WithLp.toLp 2) hzR))

end GiantVortex.InterfaceWindow
end
