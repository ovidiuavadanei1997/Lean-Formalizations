module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.IntervalL2Estimates
import GiantVortex.PositiveRayContinuousLp
import GiantVortex.RadialSignedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The magnetic gradient energy controls the profile at the origin.
Capping the magnetic profile beyond a positive radius gives the same estimate
for the excess above its value there, with the energy gap in place of total energy. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialDirect

private noncomputable def magneticCap (f : ℝ → ℝ) (s x : ℝ) :=
  if x ≤ s then f x else min (f x) (f s)

/-- Integrating the restricted derivative from the joining point allows us to
glue the two absolutely continuous pieces without any condition on their slopes. -/
private theorem ac_indicator_Ioi {g : ℝ → ℝ} {a b s : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) (hs : s ∈ uIcc a b) (hz : g s = 0) :
    AbsolutelyContinuousOnInterval ((Ioi s).indicator g) a b :=
  have hi : IntervalIntegrable ((Ioi s).indicator (deriv g)) volume a b :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      hg.intervalIntegrable_deriv).indicator measurableSet_Ioi)
  (hi.absolutelyContinuousOnInterval_intervalIntegral hs).congr fun x hx =>
    show (∫ v in s..x, (Ioi s).indicator (deriv g) v) = (Ioi s).indicator g x from
    match le_or_gt x s with
    | .inl h => by
      rw [indicator_of_notMem (show x ∉ Ioi s from not_lt.mpr h), intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le h, setIntegral_indicator measurableSet_Ioi,
        Ioc_inter_Ioi, max_eq_right h, Ioc_self, setIntegral_empty, neg_zero]
    | .inr h => by
      rw [indicator_of_mem (show x ∈ Ioi s from h), intervalIntegral.integral_of_le h.le,
        setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_self,
        ← intervalIntegral.integral_of_le h.le,
        (hg.mono (uIcc_subset_uIcc hs hx)).integral_deriv_eq_sub, hz, sub_zero]

private theorem ac_magneticCap {f : ℝ → ℝ} {a b s : ℝ}
    (hf : ∀ l r, 0 < l → l ≤ r → AbsolutelyContinuousOnInterval f l r)
    (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (magneticCap f s) a b :=
  have hl := min_le_right a s
  have hr := le_max_right b s
  have h := hf (min a s) (max b s) (lt_min ha hs) (hl.trans hr)
  have hc : AbsolutelyContinuousOnInterval (fun x => min (f x) (f s)) (min a s) (max b s) :=
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min_const
      (f s)).comp_absolutelyContinuousOnInterval h
  have hs' : s ∈ uIcc (min a s) (max b s) :=
    (uIcc_of_le (hl.trans hr)).symm ▸ (show s ∈ Icc (min a s) (max b s) from ⟨hl, hr⟩)
  have he := ac_indicator_Ioi (h.fun_sub hc) hs' (by simp only [min_self, sub_self])
  have hi : uIcc a b ⊆ uIcc (min a s) (max b s) :=
    by simpa only [uIcc_of_le hab, uIcc_of_le (hl.trans hr)] using
      Icc_subset_Icc (min_le_left a s) (le_max_left b s)
  ((h.fun_sub he).mono hi).congr fun x _ =>
    match le_or_gt x s with
    | .inl hxs => by simp only [magneticCap, ite_eq_left hxs,
        indicator_of_notMem (show x ∉ Ioi s from not_lt.mpr hxs), sub_zero]
    | .inr hxs => by simp only [magneticCap, ite_eq_right hxs.not_ge,
        indicator_of_mem (show x ∈ Ioi s from hxs), sub_sub_cancel]

private theorem deriv_magneticCap {f : ℝ → ℝ} {x s : ℝ}
    (hf : ContinuousAt f x) (hxs : x ≠ s) :
    deriv (magneticCap f s) x = deriv f x ∨ deriv (magneticCap f s) x = 0 :=
  match lt_or_gt_of_ne hxs with
  | .inl h =>
    have he : magneticCap f s =ᶠ[𝓝 x] f :=
      (eventually_lt_nhds h).mono fun _ hy => ite_eq_left hy.le
    Or.inl he.deriv_eq
  | .inr h =>
    match lt_or_ge (f x) (f s) with
    | .inl hx =>
      have he : magneticCap f s =ᶠ[𝓝 x] f :=
        ((eventually_gt_nhds h).and (hf.eventually (Iio_mem_nhds hx))).mono fun _ hy =>
          (ite_eq_right hy.1.not_ge).trans (min_eq_left hy.2.le)
      Or.inl he.deriv_eq
    | .inr hx =>
      have hm : IsLocalMax (magneticCap f s) x :=
        (eventually_gt_nhds h).mono fun y hy => by
          simp only [magneticCap, ite_eq_right h.not_ge, ite_eq_right hy.not_ge,
            min_eq_right hx, min_le_right]
      Or.inr hm.deriv_eq_zero

private theorem sq_magneticCap_le {f : ℝ → ℝ} {x s : ℝ}
    (hx : 0 ≤ f x) (hs : 0 ≤ f s) : (magneticCap f s x) ^ 2 ≤ (f x) ^ 2 :=
  match le_or_gt x s with
  | .inl h => by simp only [magneticCap, ite_eq_left h, le_refl]
  | .inr h => by simpa only [magneticCap, ite_eq_right h.not_ge] using
      pow_le_pow_left₀ (le_min hx hs) (min_le_left (f x) (f s)) 2

private theorem magneticCap_admissible {n : ℕ} {β s : ℝ}
    {U : (ℝ → ℝ) × (ℝ → ℝ)} (hU : RadialAdmissible n β U) (hs : 0 < s) :
    RadialAdmissible n β (U.1, magneticCap U.2 s) := by
  rcases hU with ⟨hφ, ha, hlocal, hnonneg, hφ0, ha0, hφInf, haInf, hM, hG, hC, hP⟩
  have hs0 := (hnonneg s hs).2
  have hb : ContinuousOn (magneticCap U.2 s) (Ioi 0) := by
    refine ContinuousOn.if (p := fun x => x ≤ s) ?_ (ha.mono inter_subset_left)
      (((continuous_id.min continuous_const).comp_continuousOn ha).mono inter_subset_left)
    rintro x ⟨_, hx⟩
    change x ∈ frontier (Iic s) at hx
    rw [frontier_Iic, mem_singleton_iff] at hx
    rw [hx, min_self]
  have hd {x : ℝ} (hx : 0 < x) (hx' : x ≠ s) :=
    deriv_magneticCap (ha.continuousAt (Ioi_mem_nhds hx)) hx'
  refine ⟨hφ, hb, ?_, ?_, hφ0, ?_, hφInf, ?_, ?_, hG, ?_, hP⟩
  · intro l r hl hlr
    have hu := hlocal l r hl hlr
    refine ⟨hu.1, ac_magneticCap (fun a b ha' hab => (hlocal a b ha' hab).2.1) hs hl hlr,
      hu.2.2.1, hu.2.2.2.1, RadialVariation.local_memLp_two_of_continuousOn hb l r hl hlr,
      hu.2.2.2.2.2.of_le (measurable_deriv _).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne s)]
      with x hx hx'
    rcases hd (hl.trans_le hx.1) hx' with h | h
    · exact le_of_eq (congrArg norm h)
    · simpa only [h, norm_zero] using norm_nonneg (deriv U.2 x)
  · intro x hx
    exact ⟨(hnonneg x hx).1, iteInduction (fun _ => (hnonneg x hx).2)
      (fun _ => le_min (hnonneg x hx).2 hs0)⟩
  · exact ha0.congr' (((eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds).mono
      fun _ hx => (ite_eq_left hx.le).symm)
  · have hlim : Tendsto (fun x => min (U.2 x) (U.2 s)) atTop (𝓝 0) := by
      simpa only [min_eq_left hs0] using haInf.min (tendsto_const_nhds (x := U.2 s))
    exact hlim.congr' ((eventually_gt_atTop s).mono fun _ hx => (ite_eq_right hx.not_ge).symm)
  · apply hM.mono_nonneg ((measurable_const.div
      (measurable_const.mul measurable_id')).mul
      ((measurable_deriv _).pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hx.le)) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (volume.ae_ne s)]
        with x hx hx'
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hx.le))
      rcases hd hx hx' with h | h
      · exact le_of_eq (congrArg (fun z : ℝ => z ^ 2) h)
      · simpa only [h, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (deriv U.2 x)
  · apply hC.mono_nonneg
      ((((continuousOn_const.div continuousOn_id (fun _ hx => ne_of_gt hx)).mul
        (hb.pow 2)).mul (hφ.pow 2)).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hx.le) (sq_nonneg _)) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sq_magneticCap_le (hnonneg x hx).2 hs0) (div_nonneg (sq_nonneg _) hx.le)) (sq_nonneg _)

private theorem magneticCap_energy {n : ℕ} {β s : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U) (hs : 0 < s) :
    let b := magneticCap U.2 s
    let D := fun x => (n : ℝ) ^ 2 / (2 * x) * (deriv U.2 x - deriv b x) ^ 2
    IntegrableOn D (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), D x) ≤
      radialEnergy n β U - radialEnergy n β (U.1, b) := by
  intro b D
  have hV := magneticCap_admissible hU hs
  have eU := RadialVariation.admissible_energy_integrable hU
  have eV := RadialVariation.admissible_energy_integrable hV
  obtain ⟨_, ha, _, hnonneg, _, _, _, _, hM, _⟩ := hU
  obtain ⟨_, _, _, _, _, _, _, _, hM', _⟩ := hV
  have he : ∀ᵐ x ∂volume.restrict (Ioi 0),
      (n : ℝ) ^ 2 / (2 * x) * (deriv U.2 x) ^ 2 -
      (n : ℝ) ^ 2 / (2 * x) * (deriv b x) ^ 2 = D x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (volume.ae_ne s)]
      with x hx hx'
    have h : deriv b x = deriv U.2 x ∨ deriv b x = 0 :=
      deriv_magneticCap (ha.continuousAt (isOpen_Ioi.mem_nhds hx)) hx'
    rcases h with h | h <;> simp only [D, h, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero]
  have hi : IntegrableOn D (Ioi 0) := (hM.sub hM').congr he
  refine ⟨hi, ?_⟩
  unfold radialEnergy
  rw [← integral_sub eU eV]
  apply integral_mono_ae hi (eU.sub eV)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, he] with x hx hex
  have hc : (n : ℝ) ^ 2 / x * (b x) ^ 2 * (U.1 x) ^ 2 ≤
      (n : ℝ) ^ 2 / x * (U.2 x) ^ 2 * (U.1 x) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_magneticCap_le (hnonneg x hx).2 (hnonneg s hs).2)
      (div_nonneg (sq_nonneg _) hx.le)) (sq_nonneg _)
  simp only [Pi.sub_apply]
  linarith only [hex, hc]

private theorem magnetic_increment {n : ℕ} {s t : ℝ} {f g : ℝ → ℝ} (hn : 1 ≤ n)
    (hs : 0 < s) (hst : s < t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hg : MemLp g 2 (volume.restrict (Icc s t)))
    (hd : ∀ᵐ x, x ∈ uIcc s t → HasDerivAt f (g x) x)
    (hi : IntegrableOn (fun x => (n : ℝ) ^ 2 / (2 * x) * g x ^ 2) (Ioi 0)) :
    (f t - f s) ^ 2 ≤ 2 * t * (t - s) *
      ∫ x in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * x) * g x ^ 2 := by
  let D := fun x => (n : ℝ) ^ 2 / (2 * x) * g x ^ 2
  have hin : Icc s t ⊆ Ioi (0 : ℝ) := fun _ hx => hs.trans_le hx.1
  have hD : 0 ≤ᵐ[volume.restrict (Ioi 0)] D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hx.le)) (sq_nonneg _)
  have hbound : (∫ x in Icc s t, g x ^ 2) ≤ 2 * t * ∫ x in Ioi (0 : ℝ), D x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi hD (Eventually.of_forall hin))
      (mul_nonneg zero_le_two (hs.trans hst).le))
    rw [← integral_const_mul]
    apply setIntegral_mono_on hg.integrable_sq ((hi.mono_set hin).const_mul _) measurableSet_Icc
    intro x hx
    have hx0 : 0 < 2 * x := mul_pos zero_lt_two (hin hx)
    have hnx : 1 ≤ 2 * t * ((n : ℝ) ^ 2 / (2 * x)) := calc
      1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
      _ = 2 * x * ((n : ℝ) ^ 2 / (2 * x)) := (mul_div_cancel₀ _ hx0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 zero_le_two)
        (div_nonneg (sq_nonneg _) hx0.le)
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hnx (sq_nonneg (g x))
  have hcs := IntervalCalculus.norm_sub_le_sqrt_sub_mul_l2_ae_derivative hf hg hd
    (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hnonneg : 0 ≤ ∫ x in Icc s t, g x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hst.le),
    Real.sq_sqrt hnonneg] at h2
  exact (h2.trans (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hst.le))).trans_eq
    (by
      dsimp only [D]
      ring)

/-- Any rise of the magnetic profile is controlled by the gap above a lower
bound for all admissible energies. -/
theorem magnetic_near_minimum {n : ℕ} {β m : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hU : RadialAdmissible n β U)
    (hl : ∀ V, RadialAdmissible n β V → m ≤ radialEnergy n β V)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (max (U.2 t - U.2 s) 0) ^ 2 ≤ 2 * t * (t - s) * (radialEnergy n β U - m) := by
  let b := magneticCap U.2 s
  have hV := magneticCap_admissible hU hs
  obtain ⟨hi, hE⟩ := magneticCap_energy hU hs
  have hu := hU.2.2.1 s t hs hst.le
  have hv := hV.2.2.1 s t hs hst.le
  have hd : ∀ᵐ x, x ∈ uIcc s t →
      HasDerivAt (fun y => U.2 y - b y) (deriv U.2 x - deriv b x) x := by
    filter_upwards [hu.2.1.ae_differentiableAt, hv.2.1.ae_differentiableAt] with x hx hy hm
    exact (hx hm).hasDerivAt.fun_sub (hy hm).hasDerivAt
  have hi' := magnetic_increment (g := fun x => deriv U.2 x - deriv b x) hn hs hst
    (hu.2.1.fun_sub hv.2.1) (hu.2.2.2.2.2.sub hv.2.2.2.2.2) hd hi
  have hm := hE.trans (sub_le_sub_left (hl _ hV) _)
  have he : U.2 t - b t - (U.2 s - b s) = max (U.2 t - U.2 s) 0 := by
    simp only [b, magneticCap, ite_eq_right hst.not_ge, ite_eq_left le_rfl, sub_self, sub_zero]
    exact (sub_inf (U.2 t) (U.2 s) (U.2 t)).trans (by
      rw [sub_self]
      exact max_comm _ _)
  rw [← he]
  exact hi'.trans (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (mul_nonneg zero_le_two (hs.trans hst).le) (sub_nonneg.mpr hst.le)))

/-- The magnetic endpoint condition passes uniformly to energy-bounded families. -/
theorem magnetic_origin_bound {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U) {r : ℝ} (hr : 0 < r) :
    (U.2 r - 1) ^ 2 ≤ 2 * r ^ 2 * radialEnergy n β U := by
  have he := RadialVariation.admissible_energy_integrable hU
  obtain ⟨_, _, hlocal, _, _, ha0, _, _, hM, _⟩ := hU
  have hm : (∫ x in Ioi (0 : ℝ), (n : ℝ) ^ 2 / (2 * x) * deriv U.2 x ^ 2) ≤
      radialEnergy n β U := by
    apply integral_mono_ae hM he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (mul_nonneg hx.le (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hx.le) (sq_nonneg _)) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (div_nonneg hβ.le zero_le_two) hx.le) (sq_nonneg _))
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [show 2 * r ^ 2 = 2 * r * (r - 0) by ring]
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := U.2 r)).sub ha0).pow 2)
    (((tendsto_const_nhds (x := 2 * r)).mul ((tendsto_const_nhds (x := r)).sub hs)).mul
      (tendsto_const_nhds (x := radialEnergy n β U))) ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with s hs0 hsr
  have h := hlocal s r hs0 hsr.le
  have hd : ∀ᵐ x, x ∈ uIcc s r → HasDerivAt U.2 (deriv U.2 x) x :=
    h.2.1.ae_differentiableAt.mono fun _ hx hx' => (hx hx').hasDerivAt
  exact (magnetic_increment hn hs0 hsr h.2.1 h.2.2.2.2.2 hd hM).trans
    (mul_le_mul_of_nonneg_left hm
      (mul_nonneg (mul_nonneg zero_le_two hr.le) (sub_nonneg.mpr hsr.le)))

end GiantVortex.RadialDirect
end
