module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed-ray dominated continuity for coefficients already identified by an
actual integral formula. Spatial integrability is produced by the common
forcing envelope. Parameter windows need not be closed or nonempty. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace GiantVortex.RightTailCoefficientContinuity

/-- One genuine uniform forcing gap proves both absolute convergence of every
weighted forcing and continuity of its fixed-ray integral on the parameter
window. No spatial integrability is assumed. -/
theorem integrable_and_continuousOn_weighted_integral
    {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    {J : Set I} {Y k F : ℝ} {mu : I → ℝ} {f : I → ℝ → ℝ}
    (hk : 0 < k) (hF : 0 ≤ F) (hmu : ContinuousOn mu J)
    (hfparam : ∀ s ∈ Ici Y, ContinuousOn (fun i => f i s) J)
    (hfmeas : ∀ i ∈ J, AEStronglyMeasurable (f i) (volume.restrict (Ici Y)))
    (hforcing : ∀ i ∈ J, ∀ s ∈ Ici Y,
      |f i s| ≤ F * Real.exp (-(mu i + k) * s)) :
    (∀ i ∈ J, IntegrableOn (fun s : ℝ => Real.exp (mu i * s) * f i s) (Ici Y)) ∧
      ContinuousOn (fun i => ∫ s : ℝ in Ici Y, Real.exp (mu i * s) * f i s) J := by
  have hmajor : Integrable (fun s : ℝ => F * Real.exp (-k * s))
      (volume.restrict (Ici Y)) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (a := -k) (by linarith) Y)).const_mul F
  have hmeas (i : I) (hi : i ∈ J) :
      AEStronglyMeasurable (fun s : ℝ => Real.exp (mu i * s) * f i s)
        (volume.restrict (Ici Y)) := by
    have he : Continuous (fun s : ℝ => Real.exp (mu i * s)) := by fun_prop
    exact (he.continuousOn.aestronglyMeasurable measurableSet_Ici).mul (hfmeas i hi)
  have hbound (i : I) (hi : i ∈ J) (s : ℝ) (hs : s ∈ Ici Y) :
      ‖Real.exp (mu i * s) * f i s‖ ≤ F * Real.exp (-k * s) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (mu i * s) * |f i s| ≤
          Real.exp (mu i * s) * (F * Real.exp (-(mu i + k) * s)) :=
        mul_le_mul_of_nonneg_left (hforcing i hi s hs) (Real.exp_pos _).le
      _ = F * Real.exp (-k * s) := by
        calc
          _ = F * (Real.exp (mu i * s) * Real.exp (-(mu i + k) * s)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hboundae (i : I) (hi : i ∈ J) :
      ∀ᵐ s ∂volume.restrict (Ici Y),
        ‖Real.exp (mu i * s) * f i s‖ ≤ F * Real.exp (-k * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact hbound i hi s hs
  refine ⟨?_, ?_⟩
  · intro i hi
    apply hmajor.mono (hmeas i hi)
    filter_upwards [hboundae i hi] with s hs
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hF (Real.exp_pos _).le)] using hs
  · apply continuousOn_of_dominated hmeas hboundae hmajor
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (Real.continuous_exp.comp_continuousOn (hmu.mul_const s)).mul (hfparam s hs)

/-- The actual coefficient is continuous on a parameter window once its
fixed-ray identity and the raw continuous/measurable forcing data are supplied.
Its integral is absolutely convergent by the same hypotheses. -/
theorem continuousOn_coefficient_of_fixed_ray_formula
    {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    {J : Set I} {Y k F : ℝ} {mu A b : I → ℝ} {f : I → ℝ → ℝ}
    (hk : 0 < k) (hF : 0 ≤ F) (hmu : ContinuousOn mu J)
    (hmupos : ∀ i ∈ J, 0 < mu i) (hb : ContinuousOn b J)
    (hfparam : ∀ s ∈ Ici Y, ContinuousOn (fun i => f i s) J)
    (hfmeas : ∀ i ∈ J, AEStronglyMeasurable (f i) (volume.restrict (Ici Y)))
    (hforcing : ∀ i ∈ J, ∀ s ∈ Ici Y,
      |f i s| ≤ F * Real.exp (-(mu i + k) * s))
    (hformula : ∀ i ∈ J, A i = b i - (1 / (2 * mu i)) *
      (∫ s : ℝ in Ici Y, Real.exp (mu i * s) * f i s)) :
    ContinuousOn A J := by
  have hint := (integrable_and_continuousOn_weighted_integral hk hF hmu
    hfparam hfmeas hforcing).2
  have hrec : ContinuousOn (fun i => 1 / (2 * mu i)) J :=
    continuousOn_const.div (continuousOn_const.mul hmu)
      (fun i hi => ne_of_gt (mul_pos (by norm_num) (hmupos i hi)))
  exact (hb.sub (hrec.mul hint)).congr (fun i hi => hformula i hi)

/-- Continuity on a neighborhood of each point gives global continuity of the
same coefficient family. The neighborhoods are proof devices, not new families. -/
theorem continuous_of_continuousOn_neighborhoods
    {I : Type*} [TopologicalSpace I] {A : I → ℝ}
    (hlocal : ∀ i : I, ∃ J : Set I, J ∈ 𝓝 i ∧ ContinuousOn A J) :
    Continuous A := by
  rw [continuous_iff_continuousAt]
  intro i
  obtain ⟨J, hJ, hA⟩ := hlocal i
  exact (hA i (mem_of_mem_nhds hJ)).continuousAt hJ

/-- Positive continuous coefficient families have one common strictly positive
lower bound on any compact parameter set, including the vacuous empty case. -/
theorem exists_common_positive_lower_bound
    {I : Type*} [TopologicalSpace I] {J : Set I} {A B : I → ℝ}
    (hJ : IsCompact J) (hA : ContinuousOn A J) (hB : ContinuousOn B J)
    (hApos : ∀ i ∈ J, 0 < A i) (hBpos : ∀ i ∈ J, 0 < B i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i ∈ J, a ≤ A i ∧ a ≤ B i := by
  obtain ⟨a, ha, hba⟩ := hJ.exists_forall_le' hA hApos
  obtain ⟨b, hb, hbb⟩ := hJ.exists_forall_le' hB hBpos
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro i hi
  exact ⟨(min_le_left _ _).trans (hba i hi), (min_le_right _ _).trans (hbb i hi)⟩

/-- On a nonempty compact window, each actual positive continuous family
attains its own minimum, and the smaller attained value is strictly positive. -/
theorem exists_positive_attained_pair_minima
    {I : Type*} [TopologicalSpace I] {J : Set I} {A B : I → ℝ}
    (hJ : IsCompact J) (hne : J.Nonempty)
    (hA : ContinuousOn A J) (hB : ContinuousOn B J)
    (hApos : ∀ i ∈ J, 0 < A i) (hBpos : ∀ i ∈ J, 0 < B i) :
    ∃ iA ∈ J, ∃ iB ∈ J, 0 < min (A iA) (B iB) ∧
      (∀ i ∈ J, A iA ≤ A i) ∧ (∀ i ∈ J, B iB ≤ B i) := by
  obtain ⟨iA, hiA, hminA⟩ := hJ.exists_isMinOn hne hA
  obtain ⟨iB, hiB, hminB⟩ := hJ.exists_isMinOn hne hB
  exact ⟨iA, hiA, iB, hiB, lt_min (hApos iA hiA) (hBpos iB hiB), hminA, hminB⟩

end GiantVortex.RightTailCoefficientContinuity

end
