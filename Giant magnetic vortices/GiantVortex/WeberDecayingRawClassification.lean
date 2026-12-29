module

public import GiantVortex.WeberDecayingRawTail
import GiantVortex.PrivateScalarFiniteContinuation
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! Continue the basis classification from a strict auxiliary tail through
all interior points, then extend both coordinates to the original endpoint. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex

theorem raw_weber_decaying_proportional (ν : Ioi (0 : ℝ)) (c : ℝ)
    (d e u up : ℝ → ℝ)
    (hdc : ContinuousOn d (Iic c)) (hec : ContinuousOn e (Iic c))
    (huc : ContinuousOn u (Iic c)) (hupc : ContinuousOn up (Iic c))
    (hd : ∀ x ∈ Iio c, HasDerivAt d (e x) x ∧
      HasDerivAt e ((x ^ 2 / 4 - (ν : ℝ) / 2) * d x) x)
    (hu : ∀ x ∈ Iio c, HasDerivAt u (up x) x ∧
      HasDerivAt up ((x ^ 2 / 4 - (ν : ℝ) / 2) * u x) x)
    (hpos : ∀ x ∈ Iic c, 0 < d x)
    (hd0 : Tendsto d atBot (𝓝 0)) (hu0 : Tendsto u atBot (𝓝 0)) :
    ∃ A : ℝ, ∀ x ∈ Iic c, u x = A * d x ∧ up x = A * e x := by
  obtain ⟨b, hbc, V, _hVpos, hclass⟩ := exists_decaying_raw_weber_classification ν c
  obtain ⟨Ad, hAd⟩ := hclass d e hdc hec hd hd0
  obtain ⟨Au, hAu⟩ := hclass u up huc hupc hu hu0
  have hAdne : Ad ≠ 0 := by
    intro hzero
    have hh := congrArg Prod.fst (hAd ⟨b, le_rfl⟩)
    simp only [hzero, zero_smul, Prod.fst_zero] at hh
    exact (hpos b hbc.le).ne' hh
  have htail : ∀ x ∈ Iic b, u x = (Au / Ad) * d x ∧ up x = (Au / Ad) * e x := by
    intro x hx
    have heq : (u x, up x) = (Au / Ad) • (d x, e x) := by
      rw [hAu ⟨x, hx⟩, hAd ⟨x, hx⟩, smul_smul, div_mul_cancel₀ Au hAdne]
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hinterior : ∀ x ∈ Iio c,
      u x = (Au / Ad) * d x ∧ up x = (Au / Ad) * e x := by
    intro x hx
    by_cases hxb : x ≤ b
    · exact htail x hxb
    · have hbx : b ≤ x := (lt_of_not_ge hxb).le
      exact PrivateScalarFiniteContinuation.scale_unique_on_Icc
        (fun t => t ^ 2 / 4 - (ν : ℝ) / 2) u up d e
        (((continuous_id.pow 2).div_const 4).sub continuous_const).continuousOn
        (fun t ht => (hu t (ht.2.trans_lt hx)).1.hasDerivWithinAt)
        (fun t ht => (hu t (ht.2.trans_lt hx)).2.hasDerivWithinAt)
        (fun t ht => (hd t (ht.2.trans_lt hx)).1.hasDerivWithinAt)
        (fun t ht => (hd t (ht.2.trans_lt hx)).2.hasDerivWithinAt)
        (htail b le_rfl).1 (htail b le_rfl).2 x ⟨hbx, le_rfl⟩
  have hvalue : EqOn u (fun x => (Au / Ad) * d x) (Iic c) :=
    (show EqOn u (fun x => (Au / Ad) * d x) (Iio c) from
      fun x hx => (hinterior x hx).1).of_subset_closure
      huc (hdc.const_mul (Au / Ad)) Iio_subset_Iic_self
      (by rw [closure_Iio])
  have hderivative : EqOn up (fun x => (Au / Ad) * e x) (Iic c) :=
    (show EqOn up (fun x => (Au / Ad) * e x) (Iio c) from
      fun x hx => (hinterior x hx).2).of_subset_closure
      hupc (hec.const_mul (Au / Ad)) Iio_subset_Iic_self
      (by rw [closure_Iio])
  exact ⟨Au / Ad, fun x hx => ⟨hvalue hx, hderivative hx⟩⟩

end GiantVortex
end
