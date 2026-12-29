module

public import GiantVortex.ContractiveFixedPointRegularity
public import GiantVortex.CompleteSubsetContraction

/-! Original-ball Banach fixed points lie strictly inside the ball, so the
local implicit branches assemble to a C¹ family on a closed parameter set. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_interior_fixedPoint_of_third_bounds {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {r : ℝ} (hr : 0 < r) (P : E → E)
    (hzero : ‖P 0‖ ≤ r/3)
    (hlip : ∀ z u : E, ‖z‖ ≤ r → ‖u‖ ≤ r → ‖P z-P u‖ ≤ (1/3:ℝ)*‖z-u‖) :
    ∃ z : E, ‖z‖ ≤ r/2 ∧ P z = z ∧
      ∀ u : E, ‖u‖ ≤ r → P u = u → u = z := by
  have hbound : ∀ z : E, ‖z‖ ≤ r → ‖P z‖ ≤ r/3+(1/3:ℝ)*‖z‖ := by
    intro z hz
    have h := hlip 0 z ((norm_zero : ‖(0:E)‖=0).trans_le hr.le) hz
    rw [zero_sub,norm_neg] at h
    exact (norm_le_insert (P 0) (P z)).trans (add_le_add hzero h)
  obtain ⟨z,hz,hu⟩ := existsUnique_fixedPoint_in_complete_set
    (s := {z : E | ‖z‖ ≤ r}) (isClosed_le continuous_norm continuous_const).isComplete
    ⟨0,(norm_zero : ‖(0:E)‖=0).trans_le hr.le⟩ P
    (fun z hz => (hbound z hz).trans (by linarith only [show ‖z‖ ≤ r from hz,hr]))
    (fun z hz u hu => by simpa only [dist_eq_norm] using hlip z u hz hu)
  refine ⟨z,?_,hz.2,fun u hnorm hfix => hu u ⟨hnorm,hfix⟩⟩
  have h := hbound z hz.1
  rw [hz.2] at h
  linarith only [h]

theorem exists_contDiffOn_ball_fixedPoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : ℝ × E → E} (hP : ContDiff ℝ 1 P)
    {s : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ C ∈ s, ‖P (C,0)‖ ≤ r/3)
    (hlip : ∀ C ∈ s, ∀ z u : E, ‖z‖ ≤ r → ‖u‖ ≤ r →
      ‖P (C,z)-P (C,u)‖ ≤ (1/3:ℝ)*‖z-u‖) :
    ∃ Z : ℝ → E, ContDiffOn ℝ 1 Z s ∧ ∀ C ∈ s,
      ‖Z C‖ ≤ r/2 ∧ P (C,Z C) = Z C ∧
      ∀ u : E, ‖u‖ ≤ r → P (C,u) = u → u = Z C := by
  have hex : ∀ C : ℝ, ∃ z : E, C ∈ s →
      ‖z‖ ≤ r/2 ∧ P (C,z) = z ∧ ∀ u : E, ‖u‖ ≤ r → P (C,u) = u → u = z := by
    intro C
    by_cases hC : C ∈ s
    · obtain ⟨z,hz⟩ := exists_interior_fixedPoint_of_third_bounds hr (fun z => P (C,z))
        (hzero C hC) (hlip C hC)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => False.elim (hC h)⟩
  choose Z hZ using hex
  exact ⟨Z,contDiffOn_fixedPoints_of_ball_contraction hP
    (fun C hC => ⟨(hZ C hC).1.trans_lt (by linarith only [hr]),(hZ C hC).2.1⟩) hlip,hZ⟩

end GiantVortex.NonlinearLeft
end
