module

public import GiantVortex.RightTangentRay
public import GiantVortex.InterfaceRightStableJointAssembly

/-! Read the actual normalized modes of Lemma 3.5 in the order Higgs,
magnetic. The two coefficients determine the entire ray, not just its value
at the observation point. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

open InterfaceJacobiRawRay InterfaceJostGlobalExtension InterfaceSpectralRates

abbrev Modes (β : Ioo (0:ℝ) 4) :=
  Fin 2 → {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution β V}

@[expose] def normalizedModes (Z : Modes β) : Prop :=
  (∀ j, Tendsto (Z j).val.1 atTop (𝓝 0) ∧ Tendsto (Z j).val.2 atTop (𝓝 0)) ∧
  ∀ j i : Fin 2,
    Tendsto (fun y : ℝ => Real.exp (mass β i*y) *
      (![(Z j).val.1 y,(Z j).val.2 y] : Fin 2 → ℝ) i) atTop (𝓝 (if i=j then (1:ℝ) else 0))

@[expose] def spansRight (Z : Modes β) (Y : ℝ) : Prop :=
  let v := fun j => cauchyState β (Z j) Y
  LinearIndependent ℝ v ∧
    interfaceRightData β Y = (Submodule.span ℝ (range v) : Set (Fin 4 → ℝ)) ∧
    Module.finrank ℝ (Submodule.span ℝ (range v)) = 2

@[expose] def classifiesRay (Z : Modes β) (K : Ioi (0:ℝ)) : Prop :=
  ∀ (w : ExteriorC2Space β K) (a : ℝ × ℝ), channels w a →
    stateMap w ∈ rawRay β K → ∀ y : Ici (K:ℝ), variationState w y =
      a.1 • cauchyState β (Z 1) y - a.2 • cauchyState β (Z 0) y

theorem uniform_frames (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ β ∈ J, ∃ Z : Modes β, normalizedModes Z ∧
      (∀ Y : ℝ, S ≤ Y → spansRight Z Y) ∧ ∀ K : Ioi (0:ℝ), classifiesRay Z K := by
  obtain ⟨S,_,_,hS,_,_,U,hc,hd,hi,_,hp,_,_,_,_,_,_,_,hr,_⟩ :=
    InterfaceRightStableJointAssembly.exists_joint_right_stable_family J hJ.closure
  refine ⟨S,hS,?_⟩
  intro β hβ
  let p : J := ⟨β,hβ⟩
  let Z : Modes β := fun j => U j p
  refine ⟨Z,⟨hd p,hc p⟩,fun Y hY => ⟨hi p Y,hp p Y hY⟩,?_⟩
  intro K w a ha hw y
  obtain ⟨c,he,hl,_⟩ := hr p K ⟨stateMap w,hw⟩
  have hh : c 0 = -a.2 := by
    have h := ha.2.neg
    simp only [← mul_neg] at h
    exact tendsto_nhds_unique (hl 0) h
  have hg : c 1 = a.1 := tendsto_nhds_unique (hl 1) ha.1
  have e : variationState w y = ∑ j : Fin 2, c j • cauchyState β (Z j) y := he y
  rw [e,Fin.sum_univ_two,hh,hg,neg_smul,add_comm,sub_eq_add_neg]

end GiantVortex.RightTail
end
