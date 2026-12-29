module

public import GiantVortex.Frozen.RadialAdmissibleV1
public import GiantVortex.Frozen.RadialEnergyV1
import GiantVortex.RadialScalarMonotonicityOfMinimum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Strict signs for a radial minimizer on the positive ray.
Use regular IVP uniqueness away from zero and the decreasing-Q argument
at a possible stationary point of the scalar profile. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialStatic

/-- For either weighted equation, a zero of a nonnegative solution gives
zero Cauchy data. On a compact interval away from the origin the value and
flux solve a linear system with bounded coefficients. -/
private theorem positive_of_weighted_equation {f w q : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0))
    (hw : ContinuousOn w (Ioi 0)) (hw₀ : ∀ t ∈ Ioi (0 : ℝ), w t ≠ 0)
    (hq : ContinuousOn q (Ioi 0))
    (hflux : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => w s * deriv f s) (q t * f t) t)
    (hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    {y : ℝ} (hy : 0 < y) (hyf : 0 < f y) :
    ∀ x ∈ Ioi (0 : ℝ), 0 < f x := fun x hx =>
  lt_of_le_of_ne (hnonneg x hx) fun hz =>
  have hmin : IsLocalMin f x :=
    (eventually_gt_nhds hx).mono fun t ht => hz.symm.le.trans (hnonneg t ht)
  let F : ℝ → ℝ × ℝ := fun t => (f t, w t * deriv f t)
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t =>
    ((w t)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (q t • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hA : ContinuousOn A (Ioi 0) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (((hw.inv₀ hw₀).smul continuousOn_const).prodMk (hq.smul continuousOn_const))
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F (A t (F t)) t :=
    have hd := (hf.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hu : HasDerivAt f ((w t)⁻¹ * (w t * deriv f t)) t :=
      (inv_mul_cancel_left₀ (hw₀ t ht) (deriv f t)).symm ▸ hd
    hu.prodMk (hflux t ht)
  let a := min x y / 2
  let b := max x y + 1
  have ha : 0 < a := half_pos (lt_min hx hy)
  have hxI : x ∈ Ioo a b :=
    ⟨(half_lt_self (lt_min hx hy)).trans_le (min_le_left x y),
      (le_max_left x y).trans_lt (lt_add_one _)⟩
  have hyI : y ∈ Ioo a b :=
    ⟨(half_lt_self (lt_min hx hy)).trans_le (min_le_right x y),
      (le_max_right x y).trans_lt (lt_add_one _)⟩
  let B : C(Icc a b, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ⟨fun t => A t, continuousOn_iff_continuous_domRestrict.mp
      (hA.mono fun _ ht => ha.trans_le ht.1)⟩
  have hL (t : ℝ) (ht : t ∈ Ioo a b) :
      LipschitzOnWith ‖B‖₊ (A t) (univ : Set (ℝ × ℝ)) :=
    (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := A t) (K := ‖B‖₊) (B.norm_coe_le_norm ⟨t, ht.1.le, ht.2.le⟩)).lipschitzOnWith
  have hxF : F x = 0 :=
    Prod.ext hz.symm ((congrArg (w x * ·) hmin.deriv_eq_zero).trans (mul_zero _))
  have hzero : EqOn F (fun _ => 0) (Ioo a b) :=
    ODE_solution_unique_of_mem_Ioo (v := fun t z => A t z) (s := fun _ => univ)
      hL hxI (fun t ht => ⟨hF t (ha.trans ht.1), mem_univ _⟩)
      (fun t _ => ⟨by simpa only [map_zero] using hasDerivAt_const t (0 : ℝ × ℝ),
        mem_univ _⟩) hxF
  hyf.ne' (congrArg Prod.fst (hzero hyI))

/-- Weak scalar monotonicity already precludes a negative turn. At a zero
of the scalar flux, its minimum would give Q = 0. Then Q' < 0 forces the
flux below zero immediately to the right. -/
private theorem scalar_deriv_pos {φ Q : ℝ → ℝ}
    (hφ : ∀ t ∈ Ioi (0 : ℝ), 0 < φ t)
    (hdφ : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ deriv φ t)
    (hflux : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => s * deriv φ s) (t * Q t * φ t) t)
    (hdQ : ∀ t ∈ Ioi (0 : ℝ), deriv φ t = 0 → deriv Q t < 0) :
    ∀ x ∈ Ioi (0 : ℝ), 0 < deriv φ x := fun x hx =>
  lt_of_le_of_ne (hdφ x hx) fun hz =>
  let p : ℝ → ℝ := fun t => t * deriv φ t
  have hpx : p x = 0 := (congrArg (x * ·) hz.symm).trans (mul_zero _)
  have hp (t : ℝ) (ht : 0 < t) : p x ≤ p t :=
    hpx.le.trans (mul_nonneg ht.le (hdφ t ht))
  have hm : IsLocalMin p x := (eventually_gt_nhds hx).mono hp
  have hQ : Q x = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (hm.hasDerivAt_eq_zero (hflux x hx))).resolve_right
      (hφ x hx).ne')).resolve_left (ne_of_gt hx)
  have hd := hdQ x hx hz.symm
  have hsl : ∀ᶠ t in 𝓝[≠] x, slope Q x t < 0 :=
    (differentiableAt_of_deriv_ne_zero hd.ne).hasDerivAt.tendsto_slope.eventually
      (eventually_lt_nhds hd)
  have hnear : ∀ᶠ t in 𝓝[>] x, Q t < 0 :=
    ((hsl.filter_mono (nhdsGT_le_nhdsNE x)).and self_mem_nhdsWithin).mono
      fun _ ht => ((slope_neg_iff_of_le ht.2.le).mp ht.1).trans_eq hQ
  let ⟨b, hb, hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hsub : Icc x b ⊆ Ioi (0 : ℝ) := fun _ ht => hx.trans_le ht.1
  let ⟨t, ht, he⟩ := exists_deriv_eq_slope p hb
    (fun s hs => (hflux s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hflux s (hx.trans hs.1)).differentiableAt.differentiableWithinAt)
  have ht₀ : 0 < t := hx.trans ht.1
  have hdneg : deriv p t < 0 :=
    (hflux t ht₀).deriv.trans_lt (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg ht₀ (hneg ht)) (hφ t ht₀))
  hdneg.not_ge ((div_nonneg (sub_nonneg.mpr (hp b (hx.trans hb)))
    (sub_nonneg.mpr hb.le)).trans he.ge)

/-- At a stationary point the scalar term makes no contribution to Q'.
The quotient a/r has strictly negative derivative there. -/
private theorem potential_deriv_neg {φ a : ℝ → ℝ} {n β x : ℝ} (hn : 0 < n)
    (hx : 0 < x) (hφ : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ a x)
    (hapos : 0 < a x) (hda : deriv a x < 0) (hdφ : deriv φ x = 0) :
    deriv (fun t => n ^ 2 * (a t / t) ^ 2 + β * (φ t ^ 2 - 1)) x < 0 :=
  have hquot := ha.hasDerivAt.fun_div (hasDerivAt_id' x) hx.ne'
  have hQ := ((hquot.fun_pow 2).const_mul (n ^ 2)).fun_add
    (((hφ.hasDerivAt.fun_pow 2).sub_const 1).const_mul β)
  have hneg : (deriv a x * x - a x) / x ^ 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ((mul_neg_of_neg_of_pos hda hx).trans hapos))
      (sq_pos_of_pos hx)
  hQ.deriv.trans_lt (by
    simpa only [hdφ, mul_zero, add_zero, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      using mul_neg_of_pos_of_neg (sq_pos_of_pos hn)
        (mul_neg_of_pos_of_neg (mul_pos zero_lt_two (div_pos hapos hx)) hneg))

/-- Every admissible global radial minimizer has values strictly between
zero and one, with strictly signed derivatives on the open ray. -/
theorem strict_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∀ r ∈ Ioi (0 : ℝ), 0 < U.1 r ∧ U.1 r < 1 ∧ 0 < U.2 r ∧ U.2 r < 1 ∧
      0 < deriv U.1 r ∧ deriv U.2 r < 0 :=
  let ⟨hφ, hp⟩ := RadialVariation.scalar_regularity_of_minimum hU hmin
  let ⟨ha, hg⟩ := RadialVariation.magnetic_regularity_of_minimum hn hU hmin
  have hdφ := RadialScalarTurn.scalar_deriv_nonneg_of_minimum hn hβ hU hmin
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  let ⟨_, hg₀, _, hacap⟩ := RadialMagnetic.magnetic_monotonicity_of_minimum hn hU hmin
  let ⟨hcφ, hca, _, hnonneg, _, ha₀, hφInf, _⟩ := hU
  have hdiffφ := hφ.differentiableOn (by norm_num)
  have hdiffa := ha.differentiableOn (by norm_num)
  have hnz : ∀ t ∈ Ioi (0 : ℝ), t ≠ 0 := fun _ ht => ne_of_gt ht
  let Q : ℝ → ℝ := fun t => (n : ℝ) ^ 2 * (U.2 t / t) ^ 2 + β * (U.1 t ^ 2 - 1)
  have hQc : ContinuousOn Q (Ioi 0) :=
    (continuousOn_const.mul ((hca.div continuousOn_id hnz).pow 2)).add
      (continuousOn_const.mul ((hcφ.pow 2).sub continuousOn_const))
  have hflux (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun s => s * deriv U.1 s) (t * Q t * U.1 t) t :=
    have ht₀ := hnz t ht
    (hp t ht).congr_deriv (by dsimp only [Q]; field_simp)
  let ⟨y, hy, hyφ⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hφInf.eventually (eventually_gt_nhds zero_lt_one))).exists
  have hφpos := positive_of_weighted_equation (w := fun t => t) hdiffφ
    continuousOn_id hnz (continuousOn_id.mul hQc) hflux
    (fun t ht => (hnonneg t ht).1) hy hyφ
  have hzpos : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  let ⟨z, hz, hza⟩ := (hzpos.and (ha₀.eventually (eventually_gt_nhds zero_lt_one))).exists
  have hapos := positive_of_weighted_equation (w := fun t => t⁻¹)
    (q := fun t => 2 * U.1 t ^ 2 / t) hdiffa
    (continuousOn_id.inv₀ hnz) (fun t ht => inv_ne_zero (hnz t ht))
    ((continuousOn_const.mul (hcφ.pow 2)).div continuousOn_id hnz)
    (fun t ht => (hg t ht).congr_deriv (by ring))
    (fun t ht => (hnonneg t ht).2) hz hza
  have hda (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : deriv U.2 t < 0 :=
    have hstrict : t⁻¹ * deriv U.2 t < 0 :=
      lt_of_le_of_ne (hg₀ t ht) fun he =>
        have hm : IsLocalMax (fun s => s⁻¹ * deriv U.2 s) t :=
          (eventually_gt_nhds ht).mono fun s hs => (hg₀ s hs).trans he.ge
        (div_pos (mul_pos (mul_pos zero_lt_two (hapos t ht))
          (sq_pos_of_pos (hφpos t ht))) ht).ne' (hm.hasDerivAt_eq_zero (hg t ht))
    Left.neg_of_mul_neg_right hstrict (inv_pos.mpr ht).le
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdpos := scalar_deriv_pos hφpos hdφ hflux fun t ht =>
    potential_deriv_neg hn₀ ht (hdiffφ.differentiableAt (isOpen_Ioi.mem_nhds ht))
      (hdiffa.differentiableAt (isOpen_Ioi.mem_nhds ht)) (hapos t ht) (hda t ht)
  fun r hr =>
    have hφlt : U.1 r < 1 :=
      lt_of_le_of_ne (hcap r hr) fun he =>
        have hm : IsLocalMax U.1 r :=
          (eventually_gt_nhds hr).mono fun s hs => (hcap s hs).trans he.ge
        (hdpos r hr).ne' hm.deriv_eq_zero
    have halt : U.2 r < 1 :=
      lt_of_le_of_ne (hacap r hr) fun he =>
        have hm : IsLocalMax U.2 r :=
          (eventually_gt_nhds hr).mono fun s hs => (hacap s hs).trans he.ge
        (hda r hr).ne hm.deriv_eq_zero
    ⟨hφpos r hr, hφlt, hapos r hr, halt, hdpos r hr, hda r hr⟩

end GiantVortex.RadialStatic
end
