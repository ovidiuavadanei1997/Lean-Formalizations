module

public import GiantVortex.WeberDecayingRawClassification
import GiantVortex.WeberDecayingRescaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every merely decaying homogeneous Weber competitor is proportional to
any positive decaying model state. No sign, derivative limit or weighted bound
is imposed on the competitor. The proof uses the recessive/dominant basis. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem weber_decaying_tail_proportional {β T : ℝ} (hβ : 0 < β)
    (d e u up : ℝ → ℝ)
    (hdc : ContinuousOn d (Ici T)) (hec : ContinuousOn e (Ici T))
    (huc : ContinuousOn u (Ici T)) (hupc : ContinuousOn up (Ici T))
    (hd : ∀ x ∈ Ioi T, HasDerivAt d (e x) x ∧
      HasDerivAt e ((β * x ^ 2 - β) * d x) x)
    (hu : ∀ x ∈ Ioi T, HasDerivAt u (up x) x ∧
      HasDerivAt up ((β * x ^ 2 - β) * u x) x)
    (hpos : ∀ x ∈ Ici T, 0 < d x)
    (hd0 : Tendsto d atTop (𝓝 0)) (hu0 : Tendsto u atTop (𝓝 0)) :
    ∃ A : ℝ, ∀ x ∈ Ici T, u x = A * d x ∧ up x = A * e x := by
  let ν : ℝ := Real.sqrt β
  have hν : 0 < ν := Real.sqrt_pos.mpr hβ
  have hνsq : ν ^ 2 = β := Real.sq_sqrt hβ.le
  let σ : ℝ := Real.sqrt (2 * ν)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσsq : σ ^ 2 = 2 * ν := Real.sq_sqrt (by positivity)
  have hDr := weber_decaying_rescaled_state hν hσ hσsq hνsq d e hdc hec hd hd0
  have hUr := weber_decaying_rescaled_state hν hσ hσsq hνsq u up huc hupc hu hu0
  have hposraw : ∀ y ∈ Iic (-σ * T), 0 < d (-y / σ) := by
    intro y hy
    apply hpos
    apply (le_div_iff₀ hσ).mpr
    linarith only [show y ≤ -σ * T from hy]
  obtain ⟨A, hA⟩ := raw_weber_decaying_proportional ⟨ν, hν⟩ (-σ * T)
    (fun y => d (-y / σ)) (fun y => -e (-y / σ) / σ)
    (fun y => u (-y / σ)) (fun y => -up (-y / σ) / σ)
    hDr.1 hDr.2.1 hUr.1 hUr.2.1 hDr.2.2.1 hUr.2.2.1
    hposraw hDr.2.2.2 hUr.2.2.2
  refine ⟨A, ?_⟩
  intro x hx
  have hy : -σ * x ∈ Iic (-σ * T) :=
    mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hσ.le)
  have hcancel : -(-σ * x) / σ = x := by
    field_simp [hσ.ne']
  have hh := hA (-σ * x) hy
  rw [hcancel] at hh
  have hjet : -up x / σ = -(A * e x) / σ := by
    calc
      -up x / σ = A * (-e x / σ) := hh.2
      _ = -(A * e x) / σ := by ring
  exact ⟨hh.1, neg_injective ((div_left_inj' hσ.ne').mp hjet)⟩

end GiantVortex
end
