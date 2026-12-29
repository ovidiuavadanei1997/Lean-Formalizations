module

public import GiantVortex.PhaseEnvelope
public import GiantVortex.MidpointContinuity
public import GiantVortex.PhaseGaussianPrimitive
import GiantVortex.PhasePrimitiveData
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reconstruction of the continuous phase by twice integrating the magnetic
equation. For midpoint m the affine intercept b is -√β m. -/
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.Midpoint

theorem phase_formula (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2)
    (K : Set (Ioo (0 : ℝ) 4)) (hK : IsCompact K) :
    (∀ β ∈ K, -Real.sqrt (β : ℝ) * m β =
      (interfaceOrbit β).2 (m β) - ∫ s in Iic (0 : ℝ), ∫ t in Iic s,
        2 * (interfaceOrbit β).2 (t + m β) * (interfaceOrbit β).1 (t + m β) ^ 2) ∧
    ContinuousOn m K ∧
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ β ∈ K, ∀ t : ℝ, t ≤ 0 →
      let U := interfaceOrbit β
      |U.1 (t + m β)| + |U.2 (t + m β) + Real.sqrt (β : ℝ) * (t + m β)| ≤
        A * Real.exp (-d * t ^ 2) := by
  obtain ⟨c, hc, Y, _, hlo⟩ := uniform_left m hm K hK
  let F := fun (β : Ioo (0 : ℝ) 4) t =>
    2 * (interfaceOrbit β).2 (t + m β) * (interfaceOrbit β).1 (t + m β) ^ 2
  let D := fun (β : Ioo (0 : ℝ) 4) t =>
    deriv (interfaceOrbit β).2 (t + m β) + Real.sqrt (β : ℝ)
  let R := fun (β : Ioo (0 : ℝ) 4) t =>
    (interfaceOrbit β).2 (t + m β) + Real.sqrt (β : ℝ) * (t + m β)
  have hcau (t : ℝ) (i : Fin 4) : Continuous (fun β =>
      CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 (t + m β) i) :=
    (continuous_apply i).comp ((continuous_state m hm).comp
      (continuous_id.prodMk (continuous_const (y := t))))
  have hgc : Continuous (fun β => (interfaceOrbit β).2 (m β)) := by
    have hh := hcau 0 2
    simp only [zero_add] at hh
    exact hh
  obtain ⟨d, A, hd, hA, hbound⟩ := shifted_envelope m hK hgc.continuousOn hc
    (Y := Y) (fun β h t ht => (hlo β h t ht).2)
  have hsol (β) : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hfcont (β) : Continuous (F β) :=
    (continuous_const.mul ((hsol β).2.1.continuous.comp
      (continuous_id.add continuous_const))).mul
      (((hsol β).1.continuous.comp (continuous_id.add continuous_const)).pow 2)
  have hfpar (t : ℝ) : Continuous (fun β => F β t) :=
    (continuous_const.mul (hcau t 2)).mul ((hcau t 0).pow 2)
  have hforce (β) (h : β ∈ K) (t : ℝ) (ht : t ≤ 0) :
      |F β t| ≤ A * Real.exp (-d * t ^ 2) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hbound β h t ht)
  obtain ⟨eqD, parD, B, hB, hD⟩ :=
    integrate_left (g := D) hA hd (fun β _ => hfcont β)
      (fun t _ => (hfpar t).continuousOn) hforce
      (fun β _ => (primitive_data β (m β)).2.1)
      (fun β _ => (primitive_data β (m β)).2.2.2)
  have hcD (β) : Continuous (D β) := continuous_iff_continuousAt.mpr fun t =>
    ((primitive_data β (m β)).2.1 t).continuousAt
  obtain ⟨eqR, parR, C, hC, hR⟩ :=
    integrate_left (g := R) hB (half_pos hd) (fun β _ => hcD β) parD hD
      (fun β _ => (primitive_data β (m β)).1)
      (fun β _ => (primitive_data β (m β)).2.2.1)
  refine ⟨?_, ?_, d/2/2, A + C, by positivity, add_pos hA hC, ?_⟩
  · intro β h
    have he : R β 0 = ∫ s in Iic (0 : ℝ), ∫ t in Iic s, F β t := by
      rw [eqR β h 0 le_rfl]
      apply setIntegral_congr_fun measurableSet_Iic
      exact fun s hs => eqD β h s hs
    change _ = _ - ∫ s in Iic (0 : ℝ), ∫ t in Iic s, F β t
    rw [← he]
    simp only [R, zero_add]
    ring
  · have hs : Continuous (fun β : Ioo (0 : ℝ) 4 => Real.sqrt (β : ℝ)) :=
      continuous_subtype_val.sqrt
    have hp := ((parR 0 le_rfl).sub hgc.continuousOn).div hs.continuousOn
      (fun β _ => (Real.sqrt_pos.mpr β.property.1).ne')
    apply hp.congr
    intro β _
    simp only [Pi.div_apply, Pi.sub_apply, R, zero_add, add_sub_cancel_left]
    exact (mul_div_cancel_left₀ (m β) (Real.sqrt_pos.mpr β.property.1).ne').symm
  · intro β h t ht U
    have he := hbound β h t ht
    have hv : |U.1 (t + m β)| ≤ A * Real.exp (-d * t ^ 2) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans he
    have ha := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (show -d ≤ -(d / 2 / 2) by linarith) (sq_nonneg t))) hA.le
    rw [add_mul]
    exact add_le_add (hv.trans ha) (hR β h t ht)

end GiantVortex.Midpoint
end
