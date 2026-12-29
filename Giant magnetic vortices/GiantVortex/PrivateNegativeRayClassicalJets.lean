module

public import GiantVortex.PrivateWeberNegativeRayExtension
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Equivalence of the closed-cut jet interface and ordinary classical jets
at each actual negative point. The point-dependent auxiliary cut x/2 is
strictly to the right of x. It is used only to type the derivative test;
the state itself has exactly the carrier Iio 0. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateNegativeRayClassicalJets

open PrivateWeberNegativeRayExtension

theorem interior_jets_of_closed_cut_jets (ν : ℝ)
    (V : C(Iio (0 : ℝ), ℝ × ℝ))
    (hV : ∀ (b : ℝ) (hb : b < 0) (x : Iic b),
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).1)
        (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
        (Iic b) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) *
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
        (Iic b) (x : ℝ)) :
    ∀ x : Iio (0 : ℝ),
      HasDerivAt
        (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
          (div_neg_of_neg_of_pos x.property (by norm_num)) t)).1)
        (V x).2 (x : ℝ) ∧
      HasDerivAt
        (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
          (div_neg_of_neg_of_pos x.property (by norm_num)) t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) * (V x).1) (x : ℝ) := by
  intro x
  have hhalf : (x : ℝ) / 2 < 0 :=
    div_neg_of_neg_of_pos x.property (by norm_num)
  have hxhalf : (x : ℝ) < (x : ℝ) / 2 := by linarith only [show (x : ℝ) < 0 from x.property]
  have hj := hV ((x : ℝ) / 2) hhalf ⟨(x : ℝ), hxhalf.le⟩
  exact ⟨hj.1.hasDerivAt (Iic_mem_nhds hxhalf),
    hj.2.hasDerivAt (Iic_mem_nhds hxhalf)⟩

theorem closed_cut_jets_of_interior_jets (ν : ℝ)
    (V : C(Iio (0 : ℝ), ℝ × ℝ))
    (hV : ∀ x : Iio (0 : ℝ),
      HasDerivAt
        (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
          (div_neg_of_neg_of_pos x.property (by norm_num)) t)).1)
        (V x).2 (x : ℝ) ∧
      HasDerivAt
        (fun t : ℝ => (V (negativeCut ((x : ℝ) / 2)
          (div_neg_of_neg_of_pos x.property (by norm_num)) t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) * (V x).1) (x : ℝ)) :
    ∀ (b : ℝ) (hb : b < 0) (x : Iic b),
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).1)
        (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).2
        (Iic b) (x : ℝ) ∧
      HasDerivWithinAt
        (fun t : ℝ => (V (negativeCut b hb t)).2)
        (((x : ℝ) ^ 2 / 4 - ν / 2) *
          (V ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩).1)
        (Iic b) (x : ℝ) := by
  intro b hb x
  let z : Iio (0 : ℝ) :=
    ⟨(x : ℝ), lt_of_le_of_lt (show (x : ℝ) ≤ b from x.property) hb⟩
  have hhalf : (z : ℝ) / 2 < 0 :=
    div_neg_of_neg_of_pos z.property (by norm_num)
  have hzhalf : (z : ℝ) < (z : ℝ) / 2 := by linarith only [show (z : ℝ) < 0 from z.property]
  have heq : (fun t : ℝ => V (negativeCut b hb t)) =ᶠ[𝓝[Iic b] (x : ℝ)]
      (fun t : ℝ => V (negativeCut ((z : ℝ) / 2) hhalf t)) := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hzhalf),
      self_mem_nhdsWithin] with t ht htB
    congr 1
    apply Subtype.ext
    change min t b = min t ((z : ℝ) / 2)
    rw [min_eq_left (show t ≤ b from htB), min_eq_left ht.le]
  have heq₁ : (fun t : ℝ => (V (negativeCut b hb t)).1) =ᶠ[𝓝[Iic b] (x : ℝ)]
      (fun t : ℝ => (V (negativeCut ((z : ℝ) / 2) hhalf t)).1) := by
    filter_upwards [heq] with t ht
    exact congrArg Prod.fst ht
  have heq₂ : (fun t : ℝ => (V (negativeCut b hb t)).2) =ᶠ[𝓝[Iic b] (x : ℝ)]
      (fun t : ℝ => (V (negativeCut ((z : ℝ) / 2) hhalf t)).2) := by
    filter_upwards [heq] with t ht
    exact congrArg Prod.snd ht
  exact ⟨(hV z).1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq₁ x.property,
    (hV z).2.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq₂ x.property⟩

end GiantVortex.PrivateNegativeRayClassicalJets

end
