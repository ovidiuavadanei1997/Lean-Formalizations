module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The explicit inverse of the manuscript's Weber scaling, retaining only
interior equations and continuous endpoint values of both state coordinates. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem weber_decaying_rescaled_state {β ν σ T : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hσsq : σ ^ 2 = 2 * ν) (hνsq : ν ^ 2 = β)
    (f fp : ℝ → ℝ) (hfc : ContinuousOn f (Ici T)) (hfpc : ContinuousOn fp (Ici T))
    (hjet : ∀ x ∈ Ioi T, HasDerivAt f (fp x) x ∧
      HasDerivAt fp ((β * x ^ 2 - β) * f x) x)
    (hzero : Tendsto f atTop (𝓝 0)) :
    ContinuousOn (fun y => f (-y / σ)) (Iic (-σ * T)) ∧
    ContinuousOn (fun y => -fp (-y / σ) / σ) (Iic (-σ * T)) ∧
    (∀ y ∈ Iio (-σ * T),
      HasDerivAt (fun z => f (-z / σ)) (-fp (-y / σ) / σ) y ∧
      HasDerivAt (fun z => -fp (-z / σ) / σ)
        ((y ^ 2 / 4 - ν / 2) * f (-y / σ)) y) ∧
    Tendsto (fun y => f (-y / σ)) atBot (𝓝 0) := by
  have hmap : MapsTo (fun y : ℝ => -y / σ) (Iic (-σ * T)) (Ici T) := by
    intro y hy
    apply (le_div_iff₀ hσ).mpr
    linarith only [show y ≤ -σ * T from hy]
  have hopen : MapsTo (fun y : ℝ => -y / σ) (Iio (-σ * T)) (Ioi T) := by
    intro y hy
    apply (lt_div_iff₀ hσ).mpr
    linarith only [show y < -σ * T from hy]
  have hcont : Continuous (fun y : ℝ => -y / σ) := continuous_neg.div_const σ
  have hcoef (y : ℝ) : (β * (-y / σ) ^ 2 - β) / σ ^ 2 = y ^ 2 / 4 - ν / 2 := by
    simp only [← hνsq, div_pow, neg_sq, hσsq]
    field_simp [hν.ne']
    ring
  have hF : ContinuousOn (fun y => f (-y / σ)) (Iic (-σ * T)) :=
    hfc.comp hcont.continuousOn hmap
  have hG : ContinuousOn (fun y => -fp (-y / σ) / σ) (Iic (-σ * T)) :=
    ((hfpc.comp hcont.continuousOn hmap).neg).div_const σ
  have hjets : ∀ y ∈ Iio (-σ * T),
      HasDerivAt (fun z => f (-z / σ)) (-fp (-y / σ) / σ) y ∧
      HasDerivAt (fun z => -fp (-z / σ) / σ)
        ((y ^ 2 / 4 - ν / 2) * f (-y / σ)) y := by
    intro y hy
    have hj := hjet (-y / σ) (hopen hy)
    have hinner : HasDerivAt (fun z : ℝ => -z / σ) (-1 / σ) y :=
      (hasDerivAt_id y).neg.div_const σ
    constructor
    · have hh := hj.1.comp y hinner
      simp only [Function.comp_def] at hh
      convert hh using 1
      ring
    · have hh := ((hj.2.comp y hinner).neg).div_const σ
      simp only [Function.comp_def, Pi.neg_apply] at hh
      convert hh using 1
      rw [← hcoef y]
      ring
  have hlim : Tendsto (fun y => f (-y / σ)) atBot (𝓝 0) :=
    hzero.comp (Filter.Tendsto.atTop_div_const hσ tendsto_neg_atBot_atTop)
  exact ⟨hF, hG, hjets, hlim⟩

end GiantVortex
end
