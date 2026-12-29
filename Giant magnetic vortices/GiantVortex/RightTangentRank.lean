module

public import GiantVortex.RightTangentFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The sign and permutation coming from the two amplitudes preserve the
stable plane. Both rank and injectivity are recorded for later use. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

open InterfaceJostGlobalExtension

theorem signed_frame_range {Z : Modes β} {Y : ℝ} (hz : spansRight Z Y)
    (L : (ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ))
    (hl : ∀ a : ℝ × ℝ, L a =
      a.1 • cauchyState β (Z 1) Y - a.2 • cauchyState β (Z 0) Y) :
    Set.range L = interfaceRightData β Y ∧
    Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧ Function.Injective L := by
  let v := fun j => cauchyState β (Z j) Y
  let E := Submodule.span ℝ (range v)
  have he : LinearMap.range L.toLinearMap = E := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      change L a ∈ E
      rw [hl]
      have hv (j : Fin 2) : v j ∈ E := Submodule.subset_span (mem_range_self j)
      exact E.sub_mem (E.smul_mem _ (hv 1)) (E.smul_mem _ (hv 0))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · refine ⟨(0,-1),?_⟩
        change L (0,-1) = v 0
        simp only [hl,v,zero_smul,neg_smul,one_smul,zero_sub,neg_neg]
      · refine ⟨(1,0),?_⟩
        change L (1,0) = v 1
        simp only [hl,v,one_smul,zero_smul,sub_zero]
  have hr : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
    rw [he]
    exact hz.2.2
  refine ⟨?_,hr,?_⟩
  · exact (congrArg (fun p : Submodule ℝ (Fin 4 → ℝ) => (p : Set (Fin 4 → ℝ))) he).trans
      hz.2.1.symm
  · have hd := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hr,Module.finrank_prod,Module.finrank_self,one_add_one_eq_two] at hd
    exact (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show Module.finrank ℝ (LinearMap.ker L.toLinearMap) = 0 by omega)))

end GiantVortex.RightTail
end
