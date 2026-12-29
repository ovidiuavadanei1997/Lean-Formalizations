module

public import GiantVortex.RightTangentCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the planar tail differs from the free modes by the
linearized Volterra response. Its norm is small uniformly on the amplitude disk. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RightTail

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Absorb the linearized response in the equation for a single direction. -/
theorem linearized_contraction_error {A : E →L[ℝ] E} {κ : ℝ} {w v : E}
    (hA : ‖A‖ ≤ κ) (hs : κ ≤ 1/2) (he : w = v + A w) :
    ‖w-v‖ ≤ κ / (1-κ) * ‖v‖ := by
  have hκ := (norm_nonneg A).trans hA
  have hw : ‖w-v‖ ≤ κ * ‖w‖ :=
    (congrArg norm (sub_eq_iff_eq_add'.mpr he)).le.trans (A.le_of_opNorm_le hA w)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hs] : 0 < 1-κ)]
  linarith only [hw, mul_le_mul_of_nonneg_left (norm_sub_norm_le w v) hκ]

private theorem variation_linear_error {c d b : ℝ} {S : E → F}
    {L : (ℝ × ℝ) →L[ℝ] E} {V : F →L[ℝ] E} {T : ℝ × ℝ → E} {a z : ℝ × ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c*d ≤ 1/2) (ho : operatorBounds L V c)
    (hS : ContDiff ℝ 2 S) (hlip : ∀ u v, ‖u‖ ≤ b → ‖v‖ ≤ b → ‖S u-S v‖ ≤ d*‖u-v‖)
    (ht : solves S L V a b T) (hz : z ∈ disk) (hu : ‖T z‖ < b) (h : ℝ × ℝ) :
    ‖d1 T z h - L h‖ ≤ 4*c*(c*d)*‖h‖ := by
  have hn : ‖fderiv ℝ S (T z)‖ ≤ d := by
    apply ((hS.differentiable (by norm_num)) (T z)).hasFDerivAt.le_of_lip' hd
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with u hu'
    exact hlip u (T z) (le_of_lt hu') hu.le
  let A := V.comp (fderiv ℝ S (T z))
  have hA : ‖A‖ ≤ c*d := (V.opNorm_comp_le _).trans
    (mul_le_mul (V.opNorm_le_bound hc ho.2) hn (norm_nonneg _) hc)
  have he : d1 T z h = L h + A (d1 T z h) :=
    first_variation hS ht.1 (fun t hmem => (ht.2 t hmem).2) hz h
  have hk := mul_nonneg hc hd
  have hr : c*d / (1-c*d) ≤ 2*(c*d) := by
    rw [div_le_iff₀ (by linarith only [hs] : 0 < 1-c*d)]
    linarith only [mul_le_mul_of_nonneg_left hs hk]
  have hh : |h.1| + |h.2| ≤ 2*‖h‖ := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, two_mul]
    exact add_le_add (norm_fst_le h) (norm_snd_le h)
  refine (linearized_contraction_error hA hs he).trans ?_
  exact (mul_le_mul hr ((ho.1 h).trans (mul_le_mul_of_nonneg_left hh hc))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Choose the error prefactor and late cutoff before the coupling, center
and chart. The estimate holds for every direction, including both coordinate axes. -/
theorem uniform_linear_error (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : Ioi (0 : ℝ), K₀ ≤ (K : ℝ) →
      let δ := A * Real.exp (-(3*ρ)*(K : ℝ))
      δ ≤ 1/16 ∧ ∀ β : Ioo (0 : ℝ) 4,
      4*ρ < min (Real.sqrt (2*(β : ℝ))) (2*Real.sqrt 2 - Real.sqrt (2*(β : ℝ))) →
      ∀ (a : ℝ × ℝ) (T : ℝ × ℝ → ExteriorC2Space β K), chartOn β K none a b T →
      ∃ L : (ℝ × ℝ) →L[ℝ] ExteriorC2Space β K, basis none L ∧
        ∀ z ∈ disk, ∀ h : ℝ × ℝ, ‖d1 T z h - L h‖ ≤ δ * ‖h‖ := by
  obtain ⟨c,hc,hop⟩ := comparison_operators ρ hρ
  have hc' := zero_lt_one.trans_le hc
  let B := 34*b + 21*b^2
  have hB : 0 < B := by unfold B; positivity
  let A := 4*c*(c*B)
  have hA : 0 < A := by unfold A; positivity
  have hd : Tendsto (fun t : ℝ => Real.exp (-(3*ρ)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos (by norm_num) hρ)))
  have ht : Tendsto (fun t : ℝ => A * Real.exp (-(3*ρ)*t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul A
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)))
  refine ⟨A,hA,max 1 N,le_max_left _ _,?_⟩
  intro K hK δ
  obtain ⟨hk,hn⟩ := max_le_iff.mp hK
  have hδ : δ ≤ 1/16 := (hN K hn).le
  let d := B * Real.exp (-(3*ρ)*(K : ℝ))
  have hd' : 0 ≤ d := by unfold d; positivity
  have he : δ = 4*c*(c*d) := by unfold δ A d; ring
  have hs : c*d ≤ 1/2 := by
    have h := le_mul_of_one_le_left (mul_nonneg hc'.le hd') (show 1 ≤ 4*c by linarith only [hc])
    exact h.trans (he.ge.trans (hδ.trans (by norm_num)))
  refine ⟨hδ,?_⟩
  intro β hg a T hT
  obtain ⟨L,V,hl,hv,ho⟩ := hop β K none hk hg (fun _ h => nomatch h) (fun _ h => nomatch h)
  obtain ⟨S,hS,_,hscaled,hlip⟩ := exists_sources β K hρ hg
  have hsol := chart_solves hb hscaled hl hv hT
  refine ⟨L,hl,?_⟩
  intro z hz h
  rw [he]
  refine variation_linear_error hc'.le hd' hs ho hS ?_ hsol hz
    ((hT.2.2 z hz).1.trans_lt (half_lt_self hb)) h
  intro u v hu hv'
  exact (hlip b hb.le u v hu hv').trans_eq (mul_right_comm _ _ _)

end GiantVortex.RightTail
end
