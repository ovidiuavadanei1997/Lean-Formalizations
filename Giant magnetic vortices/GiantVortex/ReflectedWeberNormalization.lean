module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transport and point normalization of an arbitrary classical negative-ray
Weber state. This generic helper makes no choice of a canonical model. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem reflected_weber_normalization {F G : ℝ → ℝ} {ν σ K X : ℝ}
    (hσ : 0 < σ) (hscale : σ ^ 2 = 2 * ν) (hK : -σ * K < X)
    (hFc : Continuous F) (hGc : Continuous G)
    (hF : ∀ x ∈ Iio X, HasDerivAt F (G x) x)
    (hG : ∀ x ∈ Iio X, HasDerivAt G ((x ^ 2 / 4 - ν / 2) * F x) x)
    (hpos : ∀ x ∈ Iio X, 0 < F x) (hlim : Tendsto F atBot (𝓝 0)) :
    ∃ d e : ℝ → ℝ, Continuous d ∧ Continuous e ∧ d K = 1 ∧
      Tendsto d atTop (𝓝 0) ∧
      ∀ η ∈ Ici K, 0 < d η ∧ HasDerivAt d (e η) η ∧
        HasDerivAt e ((ν ^ 2 * η ^ 2 - ν ^ 2) * d η) η ∧
        -e η / d η = σ * G (-σ * η) / F (-σ * η) := by
  let d : ℝ → ℝ := fun η => F (-σ * η) / F (-σ * K)
  let e : ℝ → ℝ := fun η => -σ * G (-σ * η) / F (-σ * K)
  have hden : 0 < F (-σ * K) := hpos _ hK
  have hdc : Continuous d := (hFc.comp (continuous_id.const_mul (-σ))).div_const _
  have hec : Continuous e := ((hGc.comp (continuous_id.const_mul (-σ))).const_mul (-σ)).div_const _
  have hdnorm : d K = 1 := div_self hden.ne'
  have hdlim : Tendsto d atTop (𝓝 0) := by
    simpa only [d, zero_div, Function.comp_apply, id_eq] using
      (hlim.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hσ))).div_const (F (-σ * K))
  refine ⟨d, e, hdc, hec, hdnorm, hdlim, ?_⟩
  intro η hη
  have hx : -σ * η < X :=
    (mul_le_mul_of_nonpos_left hη (neg_nonpos.mpr hσ.le)).trans_lt hK
  have hp := hpos _ hx
  have hd : HasDerivAt d (e η) η := by
    have hh := ((hF _ hx).comp η ((hasDerivAt_id η).const_mul (-σ))).div_const (F (-σ * K))
    simp only [Function.comp_apply] at hh
    convert hh using 1
    dsimp only [e]
    ring
  have hcoef : σ ^ 2 * ((-σ * η) ^ 2 / 4 - ν / 2) = ν ^ 2 * η ^ 2 - ν ^ 2 := by
    rw [mul_pow, neg_sq, hscale]
    ring
  have he : HasDerivAt e ((ν ^ 2 * η ^ 2 - ν ^ 2) * d η) η := by
    have hh := (((hG _ hx).comp η ((hasDerivAt_id η).const_mul (-σ))).const_mul (-σ)).div_const (F (-σ * K))
    simp only [Function.comp_apply] at hh
    convert hh using 1
    dsimp only [d]
    calc
      (ν ^ 2 * η ^ 2 - ν ^ 2) * (F (-σ * η) / F (-σ * K)) =
          (σ ^ 2 * ((-σ * η) ^ 2 / 4 - ν / 2)) * (F (-σ * η) / F (-σ * K)) := by rw [hcoef]
      _ = _ := by ring
  refine ⟨div_pos hp hden, hd, he, ?_⟩
  dsimp only [d, e]
  simp only [neg_mul] at hden hp ⊢
  field_simp [hden.ne', hp.ne']

end GiantVortex
end
