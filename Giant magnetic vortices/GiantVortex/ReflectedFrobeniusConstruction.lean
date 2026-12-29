module

public import GiantVortex.RadialFrobeniusNormalization
public import GiantVortex.ReflectedNormalizedJets
public import GiantVortex.SubtypeEndpointLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Literal continuous-map formulas for a reflected normalized power-series branch.
These formulas do not select or define the manuscript's canonical solution. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFrobenius

@[expose] noncomputable def normalizedValueMap (n : ℕ) (a b K R : ℝ) : C(Ico K R, ℝ) :=
  ⟨fun x => branch n a b (R - x) / branch n a b (R - K),
    ReflectedNormalizedJets.continuous_value (fun _ hu => branch_hasDerivAt n a b hu.1)⟩

@[expose] noncomputable def normalizedJetMap (n : ℕ) (a b K R : ℝ) : C(Ico K R, ℝ) :=
  ⟨fun x => -deriv (branch n a b) (R - x) / branch n a b (R - K),
    ReflectedNormalizedJets.continuous_first_jet
      (fun _ hu => branch_deriv_hasDerivAt n a b hu.1)⟩

theorem normalized_maps_jets (n : ℕ) (a b K R : ℝ) (x : Ico K R) :
    HasDerivWithinAt (fun t => branch n a b (R - t) / branch n a b (R - K))
      (normalizedJetMap n a b K R x) (Ico K R) (x : ℝ) ∧
    HasDerivWithinAt (fun t => -deriv (branch n a b) (R - t) / branch n a b (R - K))
      ((((n : ℝ) ^ 2 - 1 / 4) / (R - x) ^ 2 + 4 * a + 4 * b * (R - x) ^ 2) *
        normalizedValueMap n a b K R x) (Ico K R) (x : ℝ) :=
  ⟨(ReflectedNormalizedJets.first (branch_hasDerivAt n a b (sub_pos.mpr x.property.2))).hasDerivWithinAt,
   (ReflectedNormalizedJets.second (R := R) (x := (x : ℝ))
     (V := fun u : ℝ => ((n : ℝ) ^ 2 - 1 / 4) / u ^ 2 + 4 * a + 4 * b * u ^ 2)
     (branch_deriv_hasDerivAt n a b (sub_pos.mpr x.property.2))).hasDerivWithinAt⟩

theorem normalized_value_at_left (n : ℕ) (a b : ℝ) {K R : ℝ} (hKR : K < R)
    (hne : branch n a b (R - K) ≠ 0) :
    normalizedValueMap n a b K R ⟨K, le_rfl, hKR⟩ = 1 := div_self hne

theorem normalized_value_origin_limit (n : ℕ) (a b K R : ℝ) :
    Tendsto (fun x : Ico K R =>
      normalizedValueMap n a b K R x / (R - x) ^ ((n : ℝ) + 1 / 2))
      (comap (fun x : Ico K R => (x : ℝ)) (𝓝[<] R))
      (𝓝 (1 / branch n a b (R - K))) :=
  (normalized_branch_origin_limit n a b (R - K)).comp
    (SubtypeEndpointLimits.radial_endpoint_tendsto K R)

end GiantVortex.RadialFrobenius
end
