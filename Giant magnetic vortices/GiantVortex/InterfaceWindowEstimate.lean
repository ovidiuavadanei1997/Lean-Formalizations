module

public import GiantVortex.InterfaceWindowKernel
public import GiantVortex.IntervalCoercivity
public import GiantVortex.CompactParameterEnclosure

/-! The manuscript's actual finite-window estimate, including arbitrary compact parameter sets. -/

noncomputable section
public section
open Set
namespace GiantVortex.InterfaceWindow
open IntervalH2Analysis InterfacePotential
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every compact parameter set has the uniform estimate for every sufficiently large fixed cutoff. -/
theorem exists_uniform_physical_estimate (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ K₀ : ℝ, ∃ hK₀ : 0 < K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      ∃ C : ℝ, 0 < C ∧ ∀ β ∈ J, ∀ u : IntervalH2 E (-K) K,
        let hab : -K < K := (neg_lt_zero.mpr (hK₀.trans_le hK)).trans (hK₀.trans_le hK)
        ‖u‖ ≤ C * (‖secondOrderOperator hab (window β (-K) K) u‖ +
          Metric.infDist (euclideanTrace hab ⟨-K, le_rfl, hab.le⟩ u) (euclideanLeft β K) +
          Metric.infDist (euclideanTrace hab ⟨K, hab.le, le_rfl⟩ u) (euclideanRight β K)) := by
  obtain ⟨J', hJ', hord, hsub⟩ := exists_compact_ordConnected_enclosure J hJ
  obtain ⟨K₀, hK₀, hframes⟩ := exists_endpoint_frames J' hJ' hord
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  let hab : -K < K := (neg_lt_zero.mpr (hK₀.trans_le hK)).trans (hK₀.trans_le hK)
  obtain ⟨L, R, hL, hR, hinj, hrange⟩ := hframes K hK
  let : CompactSpace J' := isCompact_iff_compactSpace.mp hJ'
  obtain ⟨C, hC, hbound⟩ := exists_uniform_interval_estimate hab
    (fun β : J' => window β.val (-K) K) (continuous_window J' hJ' (-K) K)
    L hL (fun β => (hinj β).1) R hR (fun β => (hinj β).2)
    (fun β u hAu hl hr => eq_zero_of_admissible_traces hab β.val u hAu
      ((hrange β).1 ▸ hl) ((hrange β).2 ▸ hr))
  refine ⟨C, hC, fun β hβ u => ?_⟩
  have h := hbound ⟨β, hsub hβ⟩ u
  simpa only [(hrange ⟨β, hsub hβ⟩).1, (hrange ⟨β, hsub hβ⟩).2] using h

end GiantVortex.InterfaceWindow
end
