module

public import GiantVortex.WeberRawStateScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniqueness of amplitudes and of the literal continuous normalized error.
All analytic inputs here are produced by the actual state and scale theorems. -/

public section
open Set Filter
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.PrivateNormalizedRayAlgebra

theorem scale_ratio_tendsto {c A : ℝ} (d : Iic c → ℝ)
    (U W : C(Iic c, ℝ × ℝ))
    (hU : Tendsto (fun x => (U x).1 / d x)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 1)) (hW : W = A • U) :
    Tendsto (fun x => (W x).1 / d x)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 A) := by
  rw [hW]
  simpa only [ContinuousMap.smul_apply, Prod.smul_fst, smul_eq_mul,
    mul_div_assoc, mul_one] using hU.const_mul A

theorem scale_unique {c A B : ℝ} (d : Iic c → ℝ)
    (U W : C(Iic c, ℝ × ℝ))
    (hU : Tendsto (fun x => (U x).1 / d x)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 1))
    (hA : W = A • U) (hB : W = B • U) : B = A := by
  have : NeBot (comap (fun x : Iic c => (x : ℝ)) atBot) :=
    (PrivateRawRayQuotient.clamp_tendsto_atBot c).neBot
  exact tendsto_nhds_unique (scale_ratio_tendsto d U W hU hB)
    (scale_ratio_tendsto d U W hU hA)

theorem existsUnique_amplitude_error {c A : ℝ}
    (d : Iic c → ℝ) (hd : ∀ x, 0 < d x) (M : Iic c → ℝ)
    (w : Iic c →ᵇ ℝ) (U W : C(Iic c, ℝ × ℝ))
    (hUpos : ∀ x, (U x).1 = d x * w x)
    (hUnorm : Tendsto (fun x => (U x).1 / d x)
      (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 1))
    (hUerr : ∀ x, |(U x).1 / d x - 1| ≤ M x)
    (hscale : W = A • U) (hWne : W ≠ 0) :
    ∃! p : ℝ × C(Iic c, ℝ), p.1 ≠ 0 ∧
      Tendsto p.2 (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 0) ∧
      (∀ x, (W x).1 = p.1 * d x * (1 + p.2 x)) ∧
      (∀ x, |p.2 x| ≤ M x) := by
  have : NeBot (comap (fun x : Iic c => (x : ℝ)) atBot) :=
    (PrivateRawRayQuotient.clamp_tendsto_atBot c).neBot
  have hAne : A ≠ 0 := by
    intro hA
    apply hWne
    simpa only [hA, zero_smul] using hscale
  have hratio (x : Iic c) : (U x).1 / d x = w x := by
    rw [hUpos]
    exact mul_div_cancel_left₀ (w x) (hd x).ne'
  have hwlimit : Tendsto w (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 1) := by
    simpa only [hratio] using hUnorm
  have hWpos (x : Iic c) : (W x).1 = A * (d x * w x) := by
    rw [hscale]
    simp only [ContinuousMap.smul_apply, Prod.smul_fst, smul_eq_mul, hUpos]
  let ω : C(Iic c, ℝ) := ⟨fun x => w x - 1, w.continuous.sub continuous_const⟩
  refine ⟨(A, ω), ⟨hAne, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [sub_self, ω, ContinuousMap.coe_mk] using hwlimit.sub_const 1
  · intro x
    change (W x).1 = A * d x * (1 + (w x - 1))
    rw [hWpos]
    ring
  · intro x
    change |w x - 1| ≤ M x
    simpa only [hratio] using hUerr x
  · intro p hp
    have hpRatio (x : Iic c) : (W x).1 / d x = p.1 * (1 + p.2 x) := by
      rw [hp.2.2.1 x]
      field_simp [(hd x).ne']
    have hpLimit : Tendsto (fun x => (W x).1 / d x)
        (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 p.1) := by
      have hOne : Tendsto (fun _ : Iic c => (1 : ℝ))
          (comap (fun x : Iic c => (x : ℝ)) atBot) (𝓝 1) := tendsto_const_nhds
      simpa only [hpRatio, add_zero, mul_one] using
        (hOne.add hp.2.1).const_mul p.1
    have hBA : p.1 = A := tendsto_nhds_unique hpLimit
      (scale_ratio_tendsto d U W hUnorm hscale)
    apply Prod.ext hBA
    apply ContinuousMap.ext
    intro x
    change p.2 x = w x - 1
    have hf := (hp.2.2.1 x).symm.trans (hWpos x)
    rw [hBA] at hf
    have he : 1 + p.2 x = w x := by
      apply mul_left_cancel₀ (mul_ne_zero hAne (hd x).ne')
      simpa only [mul_assoc] using hf
    linarith only [he]

end GiantVortex.PrivateNormalizedRayAlgebra

end
