module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

open Set

namespace GiantVortex.RightTailParameterBounds

/-- Compact subtype closure supplies strict uniform margins inside a positive
open interval. The construction includes an empty parameter set. -/
theorem exists_uniform_open_interval_margins {I : Type*} [TopologicalSpace I]
    (J : Set I) (hJ : IsCompact (closure J)) (f : I → ℝ) (M : ℝ)
    (hf : Continuous f) (hM : 0 < M)
    (hfpos : ∀ i, 0 < f i) (hflt : ∀ i, f i < M) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < M ∧
      ∀ i ∈ closure J, l ≤ f i ∧ f i ≤ u := by
  obtain ⟨b, hb, hbl⟩ := hJ.exists_forall_le' hf.continuousOn (fun i _ => hfpos i)
  obtain ⟨d, hd, hdl⟩ := hJ.exists_forall_le'
    ((continuous_const.sub hf).continuousOn : ContinuousOn (fun i => M - f i) (closure J))
    (fun i _ => sub_pos.mpr (hflt i))
  have hq : 0 < M / 4 := by linarith only [hM]
  let l : ℝ := min b (M / 4)
  let u : ℝ := M - min d (M / 4)
  have hl : 0 < l := lt_min hb hq
  have hlu : l ≤ u := by
    dsimp only [l, u]
    linarith only [min_le_right b (M / 4), min_le_right d (M / 4), hM]
  have hu : u < M := by
    dsimp only [u]
    exact sub_lt_self M (lt_min hd hq)
  refine ⟨l, u, hl, hlu, hu, ?_⟩
  intro i hi
  constructor
  · exact (min_le_left b (M / 4)).trans (hbl i hi)
  · dsimp only [u]
    have hdi := hdl i hi
    change d ≤ M - f i at hdi
    linarith only [hdi, min_le_left d (M / 4)]

/-- The full physical beta interval has positive homogeneous defect rate
strictly below twice the magnetic rate; beta=1 is included. -/
theorem defect_rate_mem_interval (beta : Ioo (0 : ℝ) 4) :
    0 < Real.sqrt (2 * (beta : ℝ)) ∧
      Real.sqrt (2 * (beta : ℝ)) < 2 * Real.sqrt 2 := by
  have hm : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨Real.sqrt_pos.mpr (mul_pos (by norm_num) beta.property.1), ?_⟩
  apply (Real.sqrt_lt' (mul_pos (by norm_num) hm)).mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), beta.property.2]

/-- One positive lower rate and strict nonresonant upper rate work throughout
an arbitrary compactly contained parameter set and its subtype closure. -/
theorem exists_uniform_defect_rate_margins (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < 2 * Real.sqrt 2 ∧
      ∀ beta ∈ closure J,
        l ≤ Real.sqrt (2 * (beta : ℝ)) ∧ Real.sqrt (2 * (beta : ℝ)) ≤ u := by
  apply exists_uniform_open_interval_margins J hJ
    (fun beta => Real.sqrt (2 * (beta : ℝ))) (2 * Real.sqrt 2)
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_subtype_val))
    (by positivity)
  · exact fun beta => (defect_rate_mem_interval beta).1
  · exact fun beta => (defect_rate_mem_interval beta).2

end GiantVortex.RightTailParameterBounds

end
