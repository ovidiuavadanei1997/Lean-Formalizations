module

public import GiantVortex.RightTangentDerivative
public import GiantVortex.RightTangentRay
public import GiantVortex.RightTangentBase
import GiantVortex.RightTangentSource
import GiantVortex.RightTangentResponse

/-! The two independent parameters vary the coefficients of Γ and 1-Φ.
After changing back to (Φ, Γ), the differentiated fixed point is an
actual decaying Jacobi state, for every amplitude direction. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

open InterfaceJacobiRawRay

theorem jacobi_variations {b ρ : ℝ} {a : ℝ × ℝ} {T : ℝ × ℝ → ExteriorC2Space β K}
    (hρ : 0 < ρ) (hK : 1 ≤ (K:ℝ)) (hb : 0 < b)
    (hg : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (ht : chartOn β K none a b T) (hu : atInterface (T 0)) (h : ℝ × ℝ) :
    channels (d1 T 0 h) h ∧ stateMap (d1 T 0 h) ∈ rawRay β K := by
  obtain ⟨S,hS,hs,hv⟩ := variation_equation hρ hK hb hg ht
  obtain ⟨hc,he⟩ := linearTail_jets hρ (hv 0 zero_mem_disk h)
  refine ⟨hc,stateMap_mem hc ?_⟩
  intro y
  have hj := source_jacobi hS hs hu (d1 T 0 h) y
  exact ⟨(he y).1.trans hj.1, (congrArg Neg.neg (he y).2).trans hj.2⟩

end GiantVortex.RightTail
end
