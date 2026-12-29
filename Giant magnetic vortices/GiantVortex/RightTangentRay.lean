module

public import GiantVortex.RightTangentData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The two component variations give a genuine solution of the Jacobi
system on the interior with continuous Cauchy data up to the endpoint. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

open InterfaceJacobiRawRay

@[expose] def stateMap (w : ExteriorC2Space β K) : C(Ici (K:ℝ), Fin 4 → ℝ) :=
  ⟨variationState w, continuous_pi fun i => by
    fin_cases i
    · exact (fieldH w 0).continuous.neg
    · exact (fieldG w 0).continuous
    · exact (fieldH w 1).continuous.neg
    · exact (fieldG w 1).continuous⟩

private theorem decay_of_coefficient {q a : ℝ} {f : ℝ → ℝ} (hq : 0 < q)
    (hf : Tendsto (fun t => Real.exp (q*t) * f t) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-q*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hq))
  simpa only [zero_mul,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]
    using he.mul hf

theorem stateMap_mem {w : ExteriorC2Space β K} {a : ℝ × ℝ} (hc : channels w a)
    (he : ∀ y : Ici (K:ℝ),
      let P := (interfaceOrbit β).1 y
      let G := (interfaceOrbit β).2 y
      let x := fieldG w 0 y
      let z := fieldH w 0 y
      fieldG w 2 y = 4*G*P*(-z) + 2*P^2*x ∧
      -fieldH w 2 y = (G^2 + (β:ℝ)*(3*P^2-1))*(-z) + 2*G*P*x) :
    stateMap w ∈ rawRay β K := by
  apply (mem_rawRay_iff _ _ _).mpr
  have hh := decay_of_coefficient (Real.sqrt_pos.mpr (mul_pos (by norm_num) β.property.1)) hc.2
  refine ⟨?_,?_,decay_of_coefficient (Real.sqrt_pos.mpr (by norm_num)) hc.1⟩
  · intro y hy
    let s : Ici (K:ℝ) := ⟨y,hy.le⟩
    have hn := Ici_mem_nhds hy
    rw [InterfaceJacobiMatrix.field_apply]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ((hasDerivWithinAt_fieldH w 0 s).hasDerivAt hn).neg
    · exact (hasDerivWithinAt_fieldG w 0 s).hasDerivAt hn
    · exact ((hasDerivWithinAt_fieldH w 1 s).hasDerivAt hn).neg.congr_deriv (he s).2
    · exact ((hasDerivWithinAt_fieldG w 1 s).hasDerivAt hn).congr_deriv (he s).1
  · have h := hh.neg
    rw [neg_zero] at h
    exact h

end GiantVortex.RightTail
end
