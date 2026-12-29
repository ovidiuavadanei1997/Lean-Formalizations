module

public import GiantVortex.FiniteWeberModelEndpoint
public import GiantVortex.TerminalWKBModelEquation
import Mathlib.Tactic.NormNum

/-! Convergence of the literal WKB model's value and derivative at its
action base, from the actual momentum and momentum-derivative limits. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.FiniteWeber

theorem model_jets_tendsto {ι : Type*} {l : Filter ι} {p : ι → ℝ → ℝ}
    {q : ℝ → ℝ} {T : ι → ℝ} {L : ℝ}
    (hq : Continuous q) (hq2 : ContDiffOn ℝ 2 q (Ici L))
    (hq0 : ∀ x ∈ Ici L, 0 < q x)
    (hp : Tendsto (fun i => p i L) l (𝓝 (q L)))
    (hpp : Tendsto (fun i => derivWithin (p i) (Icc L (T i)) L) l (𝓝 (derivWithin q (Ici L) L)))
    (hdata : ∀ᶠ i in l, L < T i ∧ ContDiffOn ℝ 2 (p i) (Icc L (T i)) ∧
      ∀ x ∈ Icc L (T i), 0 < p i x) :
    Tendsto (fun i => model (p i) L (-1) 1 L) l (𝓝 (model q L (-1) 1 L)) ∧
      Tendsto (fun i => derivWithin (model (p i) L (-1) 1) (Icc L (T i)) L) l
        (𝓝 (derivWithin (model q L (-1) 1) (Ici L) L)) := by
  have hqL : 0 < q L := hq0 L le_rfl
  have hD : Tendsto (fun i => model (p i) L (-1) 1 L) l (𝓝 (model q L (-1) 1 L)) := by
    simp only [model_at_base]
    exact (Real.continuous_sqrt.tendsto (q L) |>.comp hp).inv₀ (Real.sqrt_pos.mpr hqL).ne'
  have hc := (hp.const_mul (-1)).sub
    (hpp.div (hp.const_mul 2) (mul_ne_zero two_ne_zero hqL.ne'))
  have ht := hc.mul hD
  have hlim := TerminalWKB.derivWithin_model_on (uniqueDiffOn_Ici L) hq
    (hq2.differentiableOn (by norm_num)) (x := L) le_rfl hqL L (-1) 1
  rw [← hlim] at ht
  refine ⟨hD, ht.congr' ?_⟩
  filter_upwards [hdata] with i hi
  exact (derivWithin_model (p i) (-1) 1 hi.1 (hi.2.1.differentiableOn (by norm_num))
    ⟨le_rfl, hi.1.le⟩ (hi.2.2 L ⟨le_rfl, hi.1.le⟩)).symm

end GiantVortex.FiniteWeber
end
