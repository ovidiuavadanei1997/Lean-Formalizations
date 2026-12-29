module

public import GiantVortex.RightTangentData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Differentiate the planar Volterra equation on the open amplitude disk,
then pass the variation to the original four Cauchy coordinates. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

theorem variation_equation {ρ b : ℝ} {a : ℝ × ℝ} {U : ℝ × ℝ → ExteriorC2Space β K}
    (hρ : 0 < ρ) (hK : 1 ≤ (K:ℝ)) (hb : 0 < b)
    (hg : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hu : chartOn β K none a b U) :
    ∃ S : ExteriorC2Space β K → Forcing K, ContDiff ℝ 2 S ∧ scaled ρ S ∧
      ∀ z ∈ disk, ∀ h : ℝ × ℝ, linearTail (d1 U z h) h ρ (d1 S (U z) (d1 U z h)) := by
  obtain ⟨_,_,hop⟩ := comparison_operators ρ hρ
  obtain ⟨L,V,hl,hv,_⟩ := hop β K none hK hg (fun _ he => nomatch he) (fun _ he => nomatch he)
  obtain ⟨S,hS,_,hs,_⟩ := exists_sources β K hρ hg
  have he := chart_solves hb hs hl hv hu
  refine ⟨S,hS,hs,?_⟩
  intro z hz h y
  let f := d1 S (U z) (d1 U z h)
  have hd : d1 U z h = L h + V f :=
    first_variation hS hu.1 (fun t ht => (he.2 t ht).2) hz h
  have heG : fieldG (d1 U z h) 0 y - h.1 * Real.exp (-Real.sqrt 2 * (y:ℝ)) =
      fieldG (V f) 0 y := by
    rw [hd, (exterior_fields_add _ _ _ _).1, (hl h y).1, mode, add_sub_cancel_left]
  have heH : fieldH (d1 U z h) 0 y - h.2 * Real.exp (-Real.sqrt (2*(β:ℝ)) * (y:ℝ)) =
      fieldH (V f) 0 y := by
    rw [hd, (exterior_fields_add _ _ _ _).2, (hl h y).2, mode, add_sub_cancel_left]
  rw [heG, heH]
  exact hv f y

theorem derivative_trace {U : ℝ × ℝ → ExteriorC2Space β K} {z : ℝ × ℝ}
    (hu : ContDiffOn ℝ 2 U disk) (hz : z ∈ disk) (h : ℝ × ℝ) :
    fderiv ℝ (fun t => cauchyTrace (U t)) z h =
      variationState (d1 U z h) ⟨K,le_rfl⟩ := by
  let x : Ici (K : ℝ) := ⟨K,le_rfl⟩
  let w := expWeight K (Real.sqrt 2)
  let v := expWeight K (Real.sqrt (2 * (β : ℝ)))
  let I := (jetSubmodule K w v).subtypeL
  let G (j : Fin 3) : ExteriorC2Space β K →L[ℝ] ℝ :=
    w x • ((BoundedContinuousFunction.evalCLM ℝ x).comp ((projectG K j).comp I))
  let H (j : Fin 3) : ExteriorC2Space β K →L[ℝ] ℝ :=
    v x • ((BoundedContinuousFunction.evalCLM ℝ x).comp ((projectH K j).comp I))
  let L : ExteriorC2Space β K →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi (φ := fun _ : Fin 4 => ℝ) ![-H 0, G 0, -H 1, G 1]
  let e : Fin 4 → ℝ := ![1,0,0,0]
  have he : (fun t => cauchyTrace (U t)) = fun t => e + L (U t) := by
    funext t i
    fin_cases i
    · exact sub_eq_add_neg _ _
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · exact (zero_add _).symm
  have hd := (hu.contDiffAt (disk_open.mem_nhds hz)).differentiableAt (by norm_num)
  rw [he]
  refine (DFunLike.congr_fun ((L.hasFDerivAt.comp z hd.hasFDerivAt).const_add e).fderiv h).trans ?_
  funext i
  fin_cases i <;> rfl

end GiantVortex.RightTail
end
