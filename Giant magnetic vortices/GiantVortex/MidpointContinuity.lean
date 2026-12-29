module

public import GiantVortex.MidpointCompactness
import GiantVortex.MidpointClassification
import GiantVortex.MidpointGaussian
import GiantVortex.InterfaceStateRegularity
import GiantVortex.InterfaceReverseScaling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of the midpoint-normalized orbits by compactness and limit
identification. A finite cover then gives a common left growth bound. -/

public section

open Set Filter Topology
open scoped Topology

namespace GiantVortex.Midpoint

private theorem identify_state (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2)
    (βs : ℕ → Ioo (0 : ℝ) 4) (β : Ioo (0 : ℝ) 4)
    (hβ : Tendsto βs atTop (𝓝 β)) (W : C(ℝ, Fin 4 → ℝ))
    (hW : ∀ T : ℝ, TendstoUniformlyOn
      (fun n x => CHMOIVP.state (interfaceOrbit (βs n)).1
        (interfaceOrbit (βs n)).2 (x + m (βs n)))
      (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T)) :
    (W : ℝ → Fin 4 → ℝ) = fun x =>
      CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 (x + m β) := by
  let V : ℕ → C(ℝ, Fin 4 → ℝ) := fun n =>
    ⟨fun t => CHMOIVP.state (interfaceOrbit (βs n)).1 (interfaceOrbit (βs n)).2 (t + m (βs n)),
      continuous_iff_continuousAt.mpr fun t => (state_deriv _ _ t).continuousAt⟩
  have hb : Tendsto (fun n => (βs n : ℝ)) atTop (𝓝 (β : ℝ)) :=
    (continuous_subtype_val.tendsto β).comp hβ
  have he := InterfaceStateLimit.hasDerivAt_interface_of_tendstoUniformlyOn_Icc
    (fun n => (βs n : ℝ)) (β : ℝ) V W hb hW (fun n x => state_deriv _ _ x)
  obtain ⟨hf, hg, hv, hode⟩ :=
    InterfaceStateRegularity.profiles_of_interface_state (β : ℝ) (W : ℝ → Fin 4 → ℝ) he
  have hp (x : ℝ) (i : Fin 4) : Tendsto (fun n => V n x i) atTop (𝓝 (W x i)) :=
    ((hW |x|).tendsto_at ⟨neg_abs_le x, le_abs_self x⟩).apply_nhds i
  have hs (x : ℝ) (n : ℕ) :=
    (interfaceOrbit_characterization (βs n)).2.1 (x + m (βs n))
  have hmid : W 0 0 = 1 / 2 := by
    refine tendsto_nhds_unique (hp 0 0) (tendsto_const_nhds.congr' ?_)
    apply Eventually.of_forall
    intro n
    change 1 / 2 = (interfaceOrbit (βs n)).1 (0 + m (βs n))
    rw [zero_add, hm]
  have hH (x : ℝ) : (W x 1) ^ 2 + (1 / 2 : ℝ) * (W x 3) ^ 2 =
      (W x 2) ^ 2 * (W x 0) ^ 2 + ((β : ℝ) / 2) * (1 - (W x 0) ^ 2) ^ 2 := by
    have hl := ((hp x 1).pow 2).add (((hp x 3).pow 2).const_mul (1 / 2 : ℝ))
    have hr := (((hp x 2).pow 2).mul ((hp x 0).pow 2)).add
      ((hb.div_const 2).mul ((((hp x 0).pow 2).const_sub 1).pow 2))
    exact tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun n =>
      (interfaceOrbit_characterization (βs n)).2.2 (x + m (βs n)))
  have hid := identify (β := β) hf hg (fun x => (hode x).1) (fun x => (hode x).2)
    hmid (fun x => ⟨ge_of_tendsto (hp x 0) (Eventually.of_forall fun n => (hs x n).1.le),
      le_of_tendsto (hp x 0) (Eventually.of_forall fun n => (hs x n).2.1.le)⟩)
    (fun x => by
      rw [(hv x).1]
      exact ge_of_tendsto (hp x 1) (Eventually.of_forall fun n => (hs x n).2.2.1.le))
    (fun x => ge_of_tendsto (hp x 2) (Eventually.of_forall fun n => (hs x n).2.2.2.1.le))
    (fun x => by
      rw [(hv x).2]
      exact ⟨le_of_tendsto_of_tendsto hb.sqrt.neg (hp x 3)
        (Eventually.of_forall fun n => (hs x n).2.2.2.2.1.le),
        le_of_tendsto (hp x 3) (Eventually.of_forall fun n => (hs x n).2.2.2.2.2.1.le)⟩)
    (fun x => by rw [(hv x).1, (hv x).2]; exact hH x) (m β) (hm β)
  funext x i
  fin_cases i
  · exact congrFun hid.1 x
  · change W x 1 = deriv (interfaceOrbit β).1 (x + m β)
    rw [← (hv x).1, hid.1, deriv_comp_add_const]
  · exact congrFun hid.2 x
  · change W x 3 = deriv (interfaceOrbit β).2 (x + m β)
    rw [← (hv x).2, hid.2, deriv_comp_add_const]

/-- Joint parameter and position continuity in midpoint coordinates.
The shifts themselves are not assumed continuous. -/
theorem continuous_state (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2) :
    Continuous (fun p : Ioo (0 : ℝ) 4 × ℝ =>
      CHMOIVP.state (interfaceOrbit p.1).1 (interfaceOrbit p.1).2 (p.2 + m p.1)) := by
  let V : Ioo (0 : ℝ) 4 → C(ℝ, Fin 4 → ℝ) := fun β =>
    ⟨fun x => CHMOIVP.state (interfaceOrbit β).1 (interfaceOrbit β).2 (x + m β),
      continuous_iff_continuousAt.mpr fun x => (state_deriv _ _ x).continuousAt⟩
  have hV : Continuous V := by
    apply continuous_iff_seqContinuous.mpr
    intro βs β hb
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨W, φ, hφ, hW⟩ := compactness m hm (fun n => βs (ns n))
    have hid := identify_state m hm (fun n => βs (ns (φ n))) β
      ((hb.comp hns).comp hφ.tendsto_atTop) W hW
    refine ⟨φ, ?_⟩
    apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
    intro U hU x
    have hw : W = V β := ContinuousMap.ext fun t => congrFun hid t
    rw [hw] at hW
    refine ⟨Icc (-(|x| + 1)) (|x| + 1), ?_, hW (|x| + 1) U hU⟩
    exact Icc_mem_nhds (by linarith only [neg_abs_le x]) (by linarith only [le_abs_self x])
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨V, hV⟩

/-- The slope of the canonical pair at the normal end follows from its
own affine boundary condition and convexity. -/
theorem slope (β : Ioo (0 : ℝ) 4) :
    Tendsto (deriv (interfaceOrbit β).2) atBot (𝓝 (-Real.sqrt (β : ℝ))) := by
  obtain ⟨hc, hs, _⟩ := interfaceOrbit_characterization β
  have h : InterfaceSolution β (interfaceOrbit β) := (hc _).mpr rfl
  have hd := tendsto_deriv_of_affine_of_eventually_nonneg_second
    (fun x => (interfaceOrbit β).2 (-x)) (Real.sqrt (β : ℝ)) 0
    (h.2.1.comp contDiff_id.neg)
    (by simpa only [Function.comp_def, add_zero, mul_neg, sub_eq_add_neg] using
      h.2.2.2.2.2.1.comp tendsto_neg_atTop_atBot)
    (Eventually.of_forall fun x => by
      rw [second_reflect]
      exact (hs (-x)).2.2.2.2.2.2.le)
  have he : deriv (fun x => (interfaceOrbit β).2 (-x)) =
      fun x => -deriv (interfaceOrbit β).2 (-x) := funext (deriv_comp_neg _)
  simpa only [Function.comp_def, he, neg_neg] using (hd.comp tendsto_neg_atBot_atTop).neg

private theorem finite_cover (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2)
    (K : Set (Ioo (0 : ℝ) 4)) (hK : IsCompact K) :
    ∃ T : ℝ, 0 < T ∧ ∀ β ∈ K,
      deriv (interfaceOrbit β).2 (-T + m β) < -(1 / T) := by
  let U : Ioi (0 : ℝ) → Set (Ioo (0 : ℝ) 4) := fun t =>
    {β | deriv (interfaceOrbit β).2 (-(t : ℝ) + m β) < -(Real.sqrt (β : ℝ) / 2) ∧
      1 / (t : ℝ) < Real.sqrt (β : ℝ) / 2}
  have ho (t : Ioi (0 : ℝ)) : IsOpen (U t) := by
    have hc : Continuous (fun β => deriv (interfaceOrbit β).2 (-(t : ℝ) + m β)) :=
      (continuous_apply 3).comp ((continuous_state m hm).comp
        (continuous_id.prodMk continuous_const))
    have hr : Continuous (fun β : Ioo (0 : ℝ) 4 => Real.sqrt (β : ℝ) / 2) :=
      (Real.continuous_sqrt.comp continuous_subtype_val).div_const _
    exact (isOpen_lt hc hr.neg).inter (isOpen_lt continuous_const hr)
  have hcover : K ⊆ ⋃ t, U t := by
    intro β _
    have hr := Real.sqrt_pos.mpr β.property.1
    have hs := (slope β).comp
      (tendsto_atBot_add_const_right atTop (m β) (tendsto_neg_atTop_atBot (G := ℝ)))
    have hp : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)))
    obtain ⟨t, ht, h₁, h₂⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((hs.eventually_lt_const (show -Real.sqrt (β : ℝ) < -(Real.sqrt (β : ℝ) / 2) by
        linarith only [hr])).and (hp.eventually_lt_const (half_pos hr)))).exists
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, h₁, h₂⟩
  have hmono : Monotone U := by
    intro t u htu β hβ
    have hd : Monotone (deriv (interfaceOrbit β).2) :=
      (strictMono_of_deriv_pos fun x =>
        ((interfaceOrbit_characterization β).2.1 x).2.2.2.2.2.2).monotone
    have ht : (t : ℝ) ≤ (u : ℝ) := htu
    exact ⟨(hd (add_le_add_left (neg_le_neg ht) (m β))).trans_lt hβ.1,
      (one_div_le_one_div_of_le t.property ht).trans_lt hβ.2⟩
  let : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_directed_cover U ho hcover hmono.directed_le
  exact ⟨t, t.property, fun β hβ => (ht hβ).1.trans (neg_lt_neg (ht hβ).2)⟩

/-- A single left cutoff and rate control every parameter in the compact
set. The directed open cover combines the slope cutoff with a positive
lower bound on half the critical slope. -/
theorem uniform_left (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2)
    (K : Set (Ioo (0 : ℝ) 4)) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y : ℝ, 0 < Y ∧ ∀ β ∈ K, ∀ y : ℝ, y ≤ -Y →
      deriv (interfaceOrbit β).2 (y + m β) ≤ -c ∧
      c * |y| ≤ (interfaceOrbit β).2 (y + m β) := by
  obtain ⟨T, hT, hs⟩ := finite_cover m hm K hK
  have hc : 0 < 1 / T := one_div_pos.mpr hT
  refine ⟨(1 / T) / 2, half_pos hc, 2 * T, by positivity, ?_⟩
  intro β hβ y hy
  obtain ⟨hcβ, hsign, _⟩ := interfaceOrbit_characterization β
  have h : InterfaceSolution β (interfaceOrbit β) := (hcβ _).mpr rfl
  have hd : Monotone (deriv (interfaceOrbit β).2) :=
    (strictMono_of_deriv_pos fun x => (hsign x).2.2.2.2.2.2).monotone
  have hder (x : ℝ) (hx : x ≤ -T + m β) :
      deriv (interfaceOrbit β).2 x ≤ -(1 / T) := (hd hx).trans (hs β hβ).le
  have hle : y + m β ≤ -T + m β := by linarith only [hT, hy]
  refine ⟨(hder _ hle).trans (by linarith only [hc]), ?_⟩
  have hsec := (convex_Iic (-T + m β)).image_sub_le_mul_sub_of_deriv_le
    h.2.1.continuous.continuousOn (h.2.1.differentiable (by norm_num)).differentiableOn
    (C := -(1 / T)) (fun x hx => hder x (show x ∈ Iic (-T + m β) from interior_subset hx))
    (y + m β) hle (-T + m β) le_rfl hle
  rw [abs_of_nonpos (show y ≤ 0 by linarith only [hy, hT])]
  linarith only [hsec, (hsign (-T + m β)).2.2.2.1, mul_le_mul_of_nonneg_left hy hc.le]

end GiantVortex.Midpoint

end
