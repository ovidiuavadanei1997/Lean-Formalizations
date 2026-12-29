module

public import GiantVortex.NonlinearLeftPhaseCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One common operator constant and cutoff for both exponents and both nonlinear charts. -/

public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_common_nonlinear_constants (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    {c p Cs B Kbase : ℝ} (hc : 0 < c)
    (hCs : 0 < Cs) (hB : 0 ≤ B) (hKbase : 4 ≤ Kbase) :
    ∃ L : ℝ, 0 < L ∧ Cs ≤ L ∧
      8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c ≤ L ∧ 8/c^2+2/c ≤ L ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, 4 ≤ K₀ ∧ Kbase ≤ K₀ ∧
      ∀ K ≥ K₀, p+2 ≤ c/2*K^2 ∧ 3*(6*L*6*ε+21*L*ε^2) ≤ K ∧
        ∀ β ∈ J, ∀ C : ℝ,
          |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2 →
          |C| * (4+2*B) ≤ ε/3 := by
  let L := max Cs (max (8*(1/(2*c)+B/(2*c)+(B/(2*c)+1))/c) (8/c^2+2/c))
  refine ⟨L,hCs.trans_le (le_max_left _ _),le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),?_⟩
  intro ε hε
  obtain ⟨Kphase,_hKphase,hphase⟩ := exists_phase_cutoff J hJ
    (show 0 ≤ 4+2*B by linarith only [hB]) hε
  let K₀ := max (max Kbase Kphase)
    (max (Real.sqrt (2*(p+2)/c)) (3*(6*L*6*ε+21*L*ε^2)))
  have hbase : Kbase ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨K₀,hKbase.trans hbase,hbase,?_⟩
  intro K hK
  have hsqrt : Real.sqrt (2*(p+2)/c) ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  refine ⟨?_,((le_max_right _ _).trans (le_max_right _ _)).trans hK,
    hphase K (((le_max_right _ _).trans (le_max_left _ _)).trans hK)⟩
  nlinarith only [(div_le_iff₀ hc).mp (Real.sqrt_le_iff.mp hsqrt).2]

end GiantVortex.NonlinearLeft
end
