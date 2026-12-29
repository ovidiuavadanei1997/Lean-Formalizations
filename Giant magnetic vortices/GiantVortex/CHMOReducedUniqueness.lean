module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness for the reduced CHMO equation

The ordinary conditional results here formalize the maximum argument in
Chapman--Howison--McLeod--Ockendon, Lemma 2.5 (journal page 123, PDF page 7).
They concern actual positive, increasing, strictly concave solutions of the
displayed reduced equation. Construction of those solutions from the original
CHMO profiles, and uniqueness modulo translation for those profiles, are
separate obligations.

Profiles are C² only on the positive half-line. Values outside that domain are
unconstrained; the endpoint at zero is a right-hand limit, not a chosen
continuous extension.
-/

public section

open Filter Set
open scoped Topology

namespace GiantVortex

private theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hp : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm, hmin] with y hy hy'
    exact le_antisymm hy hy'
  have hz : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  exact hp.ne' hz

private theorem exists_positive_localMax_on_Ioi {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hinfty : Tendsto f atTop (𝓝 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hfx₀ : 0 < f x₀) :
    ∃ x : ℝ, 0 < x ∧ 0 < f x ∧ IsLocalMax f x := by
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < f x₀ :=
    hzero.eventually (eventually_lt_nhds hfx₀)
  obtain ⟨ε, hε, hεf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  obtain ⟨a, ha, ham⟩ := exists_between (lt_min hε hx₀)
  have haε : a < ε := ham.trans_le (min_le_left ε x₀)
  have hax₀ : a < x₀ := ham.trans_le (min_le_right ε x₀)
  have hfa : f a < f x₀ := hεf ⟨ha, haε⟩
  have hlarge : ∀ᶠ x in atTop, f x < f x₀ :=
    hinfty.eventually (eventually_lt_nhds hfx₀)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hlarge
  obtain ⟨b, hb⟩ := exists_gt (max B x₀)
  have hBb : B ≤ b := (le_max_left B x₀).trans hb.le
  have hx₀b : x₀ < b := (le_max_right B x₀).trans_lt hb
  have hfb : f b < f x₀ := hB b hBb
  have hx₀mem : x₀ ∈ Icc a b := ⟨hax₀.le, hx₀b.le⟩
  have hcab : ContinuousOn f (Icc a b) := hc.mono (fun y hy => ha.trans_le hy.1)
  obtain ⟨c, hcI, hcm⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀mem⟩ hcab
  have hfc : f x₀ ≤ f c := hcm hx₀mem
  have hca : a < c := by
    by_contra hn
    have heq : c = a := le_antisymm (le_of_not_gt hn) hcI.1
    rw [heq] at hfc
    exact hfa.not_ge hfc
  have hcb : c < b := by
    by_contra hn
    have heq : c = b := le_antisymm hcI.2 (le_of_not_gt hn)
    rw [heq] at hfc
    exact hfb.not_ge hfc
  exact ⟨c, ha.trans hca, hfx₀.trans_le hfc,
    hcm.isLocalMax (Icc_mem_nhds hca hcb)⟩

/-- The pointwise obstruction at a positive maximum of the difference of two
reduced solutions: equal positive slopes and ordered negative curvatures are
incompatible with strictly ordered positive profile values. -/
theorem reduced_chmo_no_ordered_contact
    (κ R a b d p q : ℝ)
    (hκ : 0 < κ) (hR : 0 < R) (hb : 0 < b) (hba : b < a)
    (hd : 0 < d) (hpq : p ≤ q) (hq : q < 0)
    (haeq : R * p ^ 2 + κ ^ 2 * d =
      (κ ^ 2 / a) * ((1 / 2 : ℝ) * (1 - d) ^ 2 + R * d) * d)
    (hbeq : R * q ^ 2 + κ ^ 2 * d =
      (κ ^ 2 / b) * ((1 / 2 : ℝ) * (1 - d) ^ 2 + R * d) * d) : False := by
  have ha : 0 < a := hb.trans hba
  let C : ℝ := κ ^ 2 * ((1 / 2 : ℝ) * (1 - d) ^ 2 + R * d) * d
  have hbracket : 0 < (1 / 2 : ℝ) * (1 - d) ^ 2 + R * d := by
    nlinarith only [sq_nonneg (1 - d), mul_pos hR hd]
  have hC : 0 < C := mul_pos (mul_pos (sq_pos_of_pos hκ) hbracket) hd
  have heqa : R * p ^ 2 + κ ^ 2 * d = C / a := by
    rw [haeq]
    dsimp only [C]
    simp only [div_eq_mul_inv]
    ring
  have heqb : R * q ^ 2 + κ ^ 2 * d = C / b := by
    rw [hbeq]
    dsimp only [C]
    simp only [div_eq_mul_inv]
    ring
  have hright : C / a < C / b :=
    (div_lt_div_iff₀ ha hb).mpr (mul_lt_mul_of_pos_left hba hC)
  have hcurv : q ^ 2 ≤ p ^ 2 := by
    have hp : p ≤ 0 := hpq.trans hq.le
    have hmul := mul_nonneg (sub_nonneg.mpr hpq)
      (neg_nonneg.mpr (add_nonpos hp hq.le))
    nlinarith only [hmul]
  have hleft : R * q ^ 2 + κ ^ 2 * d ≤ R * p ^ 2 + κ ^ 2 * d :=
    by simpa only [add_comm] using
      add_le_add_right (mul_le_mul_of_nonneg_left hcurv hR.le) (κ ^ 2 * d)
  rw [heqa, heqb] at hleft
  exact hright.not_ge hleft

private theorem reduced_chmo_le
    (κ : ℝ) (u v : ℝ → ℝ) (hκ : 0 < κ)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hvpos : ∀ R : ℝ, 0 < R → 0 < v R)
    (huprime : ∀ R : ℝ, 0 < R → 0 < deriv u R)
    (hvsecond : ∀ R : ℝ, 0 < R → deriv (deriv v) R < 0)
    (huode : ∀ R : ℝ, 0 < R → R * (deriv (deriv u) R) ^ 2 + κ ^ 2 * deriv u R =
      (κ ^ 2 / u R) * ((1 / 2 : ℝ) * (1 - deriv u R) ^ 2 + R * deriv u R) * deriv u R)
    (hvode : ∀ R : ℝ, 0 < R → R * (deriv (deriv v) R) ^ 2 + κ ^ 2 * deriv v R =
      (κ ^ 2 / v R) * ((1 / 2 : ℝ) * (1 - deriv v R) ^ 2 + R * deriv v R) * deriv v R)
    (hu0 : Tendsto u (𝓝[>] 0) (𝓝 0)) (hv0 : Tendsto v (𝓝[>] 0) (𝓝 0))
    (huTop : Tendsto u atTop (𝓝 (1 / 2 : ℝ)))
    (hvTop : Tendsto v atTop (𝓝 (1 / 2 : ℝ))) :
    ∀ R : ℝ, 0 < R → u R ≤ v R := by
  intro R hR
  by_contra hn
  have hstrict : 0 < u R - v R := sub_pos.mpr (lt_of_not_ge hn)
  let f : ℝ → ℝ := fun r => u r - v r
  have hfc : ContinuousOn f (Ioi 0) := hu.continuousOn.sub hv.continuousOn
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using hu0.sub hv0
  have hfTop : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_self] using huTop.sub hvTop
  obtain ⟨c, hc, hfcpos, hmax⟩ := exists_positive_localMax_on_Ioi hfc hf0 hfTop hR hstrict
  have huc : ContDiffAt ℝ 2 u c := hu.contDiffAt (Ioi_mem_nhds hc)
  have hvc : ContDiffAt ℝ 2 v c := hv.contDiffAt (Ioi_mem_nhds hc)
  have hdu : DifferentiableAt ℝ u c := huc.differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ v c := hvc.differentiableAt (by norm_num)
  have hddu : DifferentiableAt ℝ (deriv u) c :=
    (huc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hddv : DifferentiableAt ℝ (deriv v) c :=
    (hvc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdf : deriv f c = deriv u c - deriv v c := deriv_sub hdu hdv
  have hd : deriv u c = deriv v c := by
    have hz := hmax.deriv_eq_zero
    linarith only [hdf, hz]
  have hnear : deriv f =ᶠ[𝓝 c] (fun r => deriv u r - deriv v r) := by
    filter_upwards [Ioi_mem_nhds hc] with r hr
    exact deriv_sub
      ((hu.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num))
      ((hv.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num))
  have hddf : deriv (deriv f) c = deriv (deriv u) c - deriv (deriv v) c :=
    hnear.deriv_eq.trans (deriv_sub hddu hddv)
  have hddle : deriv (deriv u) c ≤ deriv (deriv v) c := by
    have hm := second_deriv_nonpos_of_localMax hmax (huc.sub hvc).continuousAt
    rw [hddf] at hm
    exact sub_nonpos.mp hm
  have hveq : c * (deriv (deriv v) c) ^ 2 + κ ^ 2 * deriv u c =
      (κ ^ 2 / v c) * ((1 / 2 : ℝ) * (1 - deriv u c) ^ 2 + c * deriv u c) *
        deriv u c := by
    rw [hd]
    exact hvode c hc
  exact reduced_chmo_no_ordered_contact κ c (u c) (v c) (deriv u c)
    (deriv (deriv u) c) (deriv (deriv v) c) hκ hc (hvpos c hc)
    (sub_pos.mp hfcpos) (huprime c hc) hddle (hvsecond c hc) (huode c hc) hveq

/-- Two positive, increasing, strictly concave classical reduced CHMO solutions
with the source's two endpoint values agree on the positive half-line. No value
or differentiability at zero or at negative arguments is required. This is the
reduced-equation uniqueness step, not uniqueness for the original CHMO system. -/
theorem reduced_chmo_eqOn
    (κ : ℝ) (u v : ℝ → ℝ) (hκ : 0 < κ)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hupos : ∀ R : ℝ, 0 < R → 0 < u R)
    (hvpos : ∀ R : ℝ, 0 < R → 0 < v R)
    (huprime : ∀ R : ℝ, 0 < R → 0 < deriv u R)
    (hvprime : ∀ R : ℝ, 0 < R → 0 < deriv v R)
    (husecond : ∀ R : ℝ, 0 < R → deriv (deriv u) R < 0)
    (hvsecond : ∀ R : ℝ, 0 < R → deriv (deriv v) R < 0)
    (huode : ∀ R : ℝ, 0 < R → R * (deriv (deriv u) R) ^ 2 + κ ^ 2 * deriv u R =
      (κ ^ 2 / u R) * ((1 / 2 : ℝ) * (1 - deriv u R) ^ 2 + R * deriv u R) * deriv u R)
    (hvode : ∀ R : ℝ, 0 < R → R * (deriv (deriv v) R) ^ 2 + κ ^ 2 * deriv v R =
      (κ ^ 2 / v R) * ((1 / 2 : ℝ) * (1 - deriv v R) ^ 2 + R * deriv v R) * deriv v R)
    (hu0 : Tendsto u (𝓝[>] 0) (𝓝 0)) (hv0 : Tendsto v (𝓝[>] 0) (𝓝 0))
    (huTop : Tendsto u atTop (𝓝 (1 / 2 : ℝ)))
    (hvTop : Tendsto v atTop (𝓝 (1 / 2 : ℝ))) : EqOn u v (Ioi 0) := by
  intro R hR
  exact le_antisymm
    (reduced_chmo_le κ u v hκ hu hv hvpos huprime hvsecond huode hvode hu0 hv0 huTop hvTop R hR)
    (reduced_chmo_le κ v u hκ hv hu hupos hvprime husecond hvode huode hv0 hu0 hvTop huTop R hR)

end GiantVortex

end
