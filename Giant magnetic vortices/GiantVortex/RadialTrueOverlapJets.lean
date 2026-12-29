module

public import GiantVortex.RadialFiniteWeberSymbolCalculus
public import GiantVortex.RadialFiniteWeberProfiles
import Mathlib.Tactic.NormNum

/-! Local smoothness and endpoint jet identification for the positive overlap symbol. -/

public section
open Set
namespace GiantVortex.RadialTrueOverlap

theorem positive_symbol_contDiffAt {Γ : ℝ → ℝ} {β R x : ℝ}
    (hΓ : ContDiffAt ℝ 2 Γ x) (hr : R - x ≠ 0)
    (hq : 0 < Γ x ^ 2 - β - 1 / (4 * (R - x) ^ 2)) :
    ContDiffAt ℝ 2 (fun η => Real.sqrt (Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))) x := by
  have hrad : ContDiffAt ℝ 2 (fun η : ℝ => R - η) x := contDiffAt_const.sub contDiffAt_id
  have hd : (4 : ℝ) * (R - x) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)
  exact (((hΓ.pow 2).sub contDiffAt_const).sub (contDiffAt_const.div (contDiffAt_const.mul (hrad.pow 2)) hd)).sqrt hq.ne'

theorem closed_jets_eq_deriv_of_germs {f : ℝ → ℝ} {L T : ℝ}
    (hLT : L < T) (hf : ∀ x ∈ Icc L T, ContDiffAt ℝ 2 f x) :
    ∀ x ∈ Icc L T,
      derivWithin f (Icc L T) x = deriv f x ∧
      derivWithin (derivWithin f (Icc L T)) (Icc L T) x = deriv (deriv f) x := by
  have hs : UniqueDiffOn ℝ (Icc L T) := uniqueDiffOn_Icc hLT
  have hfirst : EqOn (derivWithin f (Icc L T)) (deriv f) (Icc L T) := fun x hx => ((hf x hx).differentiableAt (by norm_num)).derivWithin (hs x hx)
  intro x hx
  have hdd : DifferentiableAt ℝ (deriv f) x := ((hf x hx).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ⟨hfirst hx, (derivWithin_congr hfirst (hfirst hx)).trans (hdd.derivWithin (hs x hx))⟩

theorem positive_symbol_closed_jets {Γ : ℝ → ℝ} {β R L T : ℝ}
    (hLT : L < T) (hTR : T < R) (hΓ : ContDiffOn ℝ 2 Γ (Iio R))
    (hp : ∀ x ∈ Icc L T, 0 < Real.sqrt (Γ x ^ 2 - β - 1 / (4 * (R - x) ^ 2))) :
    let p : ℝ → ℝ := fun η => Real.sqrt (Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))
    ∀ x ∈ Icc L T,
      derivWithin p (Icc L T) x = deriv p x ∧
      derivWithin (derivWithin p (Icc L T)) (Icc L T) x = deriv (deriv p) x := by
  have hlocal : ∀ x ∈ Icc L T, ContDiffAt ℝ 2 (fun η => Real.sqrt (Γ η ^ 2 - β - 1 / (4 * (R - η) ^ 2))) x := fun x hx => positive_symbol_contDiffAt (hΓ.contDiffAt (Iio_mem_nhds (hx.2.trans_lt hTR))) (sub_pos.mpr (hx.2.trans_lt hTR)).ne' (Real.sqrt_pos.mp (hp x hx))
  exact closed_jets_eq_deriv_of_germs hLT hlocal

end GiantVortex.RadialTrueOverlap
end
