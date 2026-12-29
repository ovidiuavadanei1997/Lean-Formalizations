module

public import GiantVortex.ContinuousFrames
public import GiantVortex.Frozen.InterfaceMatchingV1
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases

/-! Continuous finite frames for the actual admissible endpoint sets, produced by nearBPS. -/

noncomputable section
@[expose] public section
open Set Filter Topology
namespace GiantVortex.InterfaceWindow
open ContinuousSubspaces
local notation "P" => Ioo (0 : ℝ) 4
local notation "Z" => EuclideanSpace ℝ (Fin 4)

/-- The literal finite-ratio left endpoint class, including zero scalar amplitude. -/
def leftData (β : P) (K : ℝ) : Set (Fin 4 → ℝ) :=
  {z | ∃ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U ∧
    (∃ A : ℝ, Tendsto (fun y : ℝ => U.1 y /
      (Real.rpow |y| ((Real.sqrt (β : ℝ) - 1) / 2) *
        Real.exp (-Real.sqrt (β : ℝ) * y ^ 2 / 2))) atBot (𝓝 A)) ∧
    Tendsto U.2 atBot (𝓝 0) ∧ Tendsto (deriv U.2) atBot (𝓝 0) ∧
    z = ![U.1 (-K), U.2 (-K), deriv U.1 (-K), deriv U.2 (-K)]}

/-- The left admissible set in the manuscript's Euclidean norm. -/
def euclideanLeft (β : P) (K : ℝ) : Set Z := (WithLp.toLp 2) '' leftData β K

/-- The right admissible set in the manuscript's Euclidean norm. -/
def euclideanRight (β : P) (K : ℝ) : Set Z := (WithLp.toLp 2) '' interfaceRightData β K

/-- The actual endpoint spaces have continuous injective frames at every common sufficiently large cutoff. -/
theorem exists_endpoint_frames (J : Set P) (hJ : IsCompact J) (hord : OrdConnected J) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ L : J → (Fin 1 → ℝ) →L[ℝ] Z, ∃ R : J → (Fin 2 → ℝ) →L[ℝ] Z,
        Continuous L ∧ Continuous R ∧
        (∀ β, Function.Injective (L β) ∧ Function.Injective (R β)) ∧
        ∀ β, range (L β) = euclideanLeft β.val K ∧ range (R β) = euclideanRight β.val K := by
  obtain ⟨K₀, hK₀, _cR, _hcR, _CR, _hCR, H, G, hdata, hcont, _hasym, hleft⟩ :=
    (interface_matching J hJ hord).2
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨ell, hell, hellData, _hmatch⟩ := hleft K hK
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  let V : J → Fin 2 → (Fin 4 → ℝ) := fun β =>
    ![![(H β).val.1 K, (H β).val.2 K, deriv (H β).val.1 K, deriv (H β).val.2 K],
      ![(G β).val.1 K, (G β).val.2 K, deriv (G β).val.1 K, deriv (G β).val.2 K]]
  let L : J → (Fin 1 → ℝ) →L[ℝ] Z := fun β => frame (fun _ => e (ell β))
  let R : J → (Fin 2 → ℝ) →L[ℝ] Z := fun β => frame (fun i => e (V β i))
  have hcL : Continuous L := continuous_frame _ (continuous_pi fun _ => e.continuous.comp hell)
  have hcV : Continuous (fun β : J => fun i => e (V β i)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact e.continuous.comp (hcont K hK).1
    · exact e.continuous.comp (hcont K hK).2
  refine ⟨L, R, hcL, continuous_frame _ hcV, ?_, ?_⟩
  · intro β
    constructor
    · apply injective_frame
      apply linearIndependent_unique_iff.mpr
      intro hz
      have he : ell β = 0 := e.injective (hz.trans (map_zero e).symm)
      exact one_ne_zero ((hellData β).1.symm.trans (congrFun he 0))
    · exact injective_frame ((hdata β K hK).1.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective))
  · intro β
    constructor
    · calc
        range (L β) = e '' (Submodule.span ℝ (range (fun _ : Fin 1 => ell β)) : Set (Fin 4 → ℝ)) :=
          range_frame_map e.toContinuousLinearMap (fun _ : Fin 1 => ell β)
        _ = e '' (Submodule.span ℝ {ell β} : Set (Fin 4 → ℝ)) := by rw [range_const]
        _ = euclideanLeft β.val K :=
          congrArg (fun S : Set (Fin 4 → ℝ) => e '' S) (hellData β).2.symm
    · calc
        range (R β) = e '' (Submodule.span ℝ (range (V β)) : Set (Fin 4 → ℝ)) :=
          range_frame_map e.toContinuousLinearMap (V β)
        _ = euclideanRight β.val K := by
          dsimp only [euclideanRight]
          rw [(hdata β K hK).2]
          rfl

end GiantVortex.InterfaceWindow
end
