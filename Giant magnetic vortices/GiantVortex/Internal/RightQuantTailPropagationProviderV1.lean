module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.Frozen.BoundaryConvergenceV1
import GiantVortex.IntervalH2Representatives
import GiantVortex.EuclideanPairCalculus
import GiantVortex.RadialRadiusThreshold
import GiantVortex.RadialTranslationDerivatives
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import GiantVortex.RightTangentDerivative
import GiantVortex.RightComparisonMaps
import GiantVortex.RightComparisonSmall
import GiantVortex.RightControlSegment
import GiantVortex.ExteriorBesselPolynomialSources
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import GiantVortex.RightControlCanonical
import GiantVortex.RightPhysicalMatch
import GiantVortex.ExteriorBesselPhysicalCoefficients
import GiantVortex.PairedHalfLineC2Construction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import GiantVortex.RightComparisonNorm
import GiantVortex.ExteriorBesselGreenIdentification
import GiantVortex.RightTailCanonicalInput
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Exp

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section ElevenWindow
open IntervalH2Analysis

-- Identify the two classical coordinates at every point, including both endpoints.
private theorem eleven_window_pair {K : ℝ} (hk : -K < K)
    (V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-K) K) (i : Fin 2)
    (u v : ℝ → ℝ)
    (hu : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 1 u y)
    (hv : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 1 v y)
    (he : V.val i.castSucc =ᵐ[volume.restrict (Icc (-K) K)]
      (fun y => WithLp.toLp 2 ![u y, v y]))
    {D : ℝ} (hD : traceConstant (-K) K * ‖V.val‖ ≤ D) :
    ∀ y ∈ Icc (-K) K, |u y| ≤ D ∧ |v y| ≤ D := by
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun y => WithLp.toLp 2 ![u y, v y]
  have hc : ContinuousOn z (Icc (-K) K) := fun y hy =>
    (EuclideanPair.contDiffAt_pair (hu y hy) (hv y hy)).continuousAt.continuousWithinAt
  let w : C(Icc (-K) K, EuclideanSpace ℝ (Fin 2)) := ⟨fun x => z x, hc.domRestrict⟩
  have hw : w = representative hk i V :=
    (representative_iff hk i V w).mpr (he.mono fun _ h _ => h)
  intro y hy
  have h : ‖z y‖ ≤ D := by
    change ‖w ⟨y, hy⟩‖ ≤ D
    rw [hw]
    exact (norm_representative_apply_le hk i V ⟨y, hy⟩).trans hD
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ⟨(PiLp.norm_apply_le (z y) 0).trans h, (PiLp.norm_apply_le (z y) 1).trans h⟩

private theorem eleven_window (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (ho : OrdConnected J) (K : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        let Φ := fun y => U.1 (R + y)
        let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
        let f := (interfaceOrbit β).1
        let g := (interfaceOrbit β).2
        1 ≤ R ∧ ∀ y ∈ Icc (-K) K,
          |Φ y - f y| ≤ B/R ∧ |Γ y - g y| ≤ B/R ∧
          |deriv Φ y - deriv f y| ≤ B/R ∧ |deriv Γ y - deriv g y| ≤ B/R := by
  have hk := neg_lt_self (zero_lt_one.trans_le hK)
  have hk₀ := zero_le_one.trans hK
  obtain ⟨C, hC, N, hN, hgraph⟩ := boundary_convergence J hJ ho K hk₀
  obtain ⟨b, hb, hbJ⟩ := hJ.exists_forall_le'
    (continuous_subtype_val.continuousOn : ContinuousOn
      (fun β : Ioo (0 : ℝ) 4 => (β : ℝ)) J) (fun β _ => β.property.1)
  obtain ⟨L, _, hlarge⟩ :=
    RadialCore.exists_uniform_radius_ge b hb (K + 1) (add_nonneg hk₀ zero_le_one)
  let T := traceConstant (-K) K
  have hT : 0 ≤ T := traceConstant_nonneg hk
  refine ⟨T * C + 1, add_pos_of_nonneg_of_pos (mul_nonneg hT hC.le) one_pos,
    max N L, hN.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R Φ Γ f g
  obtain ⟨hn₀, hn₁⟩ := max_le_iff.mp hn
  have hr := (radialMagneticRadius_characterization (hN.trans hn₀) β.property.1 hU hmin R).mpr rfl
  have hKR := hlarge n hn₁ β (hbJ β hβ) β.property.2.le U hU hmin R hr.1 hr.2
  have hpos : ∀ y ∈ Icc (-K) K, 0 < R + y := fun y hy => by linarith only [hKR, hy.1]
  obtain ⟨hφ, ha, _⟩ := RadialVariation.classical_equations_of_minimum
    (le_trans (by decide : 1 ≤ 2) (hN.trans hn₀)) hU hmin
  have hΦ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Φ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_translate hφ (hpos y hy)
  have hΓ : ∀ y ∈ Icc (-K) K, ContDiffAt ℝ 2 Γ y :=
    fun y hy => RadialTranslationCalculus.contDiffAt_weighted_translate ha (hpos y hy)
  have hs : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hf : ContDiff ℝ 2 f := hs.1
  have hg : ContDiff ℝ 2 g := hs.2.1
  obtain ⟨V, he₀, he₁, hV, _⟩ := hgraph β hβ n hn₀ U hU hmin
  have hD : T * ‖V.val‖ ≤ (T * C + 1) / R := by
    refine (mul_le_mul_of_nonneg_left hV hT).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.1.le
  have h₀ := eleven_window_pair hk V 0 (fun y => Φ y - f y) (fun y => Γ y - g y)
    (fun y hy => ((hΦ y hy).sub hf.contDiffAt).of_le (by decide))
    (fun y hy => ((hΓ y hy).sub hg.contDiffAt).of_le (by decide)) he₀ hD
  have h₁ := eleven_window_pair hk V 1 (fun y => deriv Φ y - deriv f y)
    (fun y => deriv Γ y - deriv g y)
    (fun y hy => ((hΦ y hy).derivWithin (m := 1) (by decide)).sub
      (hf.contDiffAt.derivWithin (m := 1) (by decide)))
    (fun y hy => ((hΓ y hy).derivWithin (m := 1) (by decide)).sub
      (hg.contDiffAt.derivWithin (m := 1) (by decide))) he₁ hD
  exact ⟨(le_add_of_nonneg_left hk₀).trans hKR,
    fun y hy => ⟨(h₀ y hy).1, (h₀ y hy).2, h₁ y hy⟩⟩

end ElevenWindow
end GiantVortex.Internal
end

public section
open Set GiantVortex.PairedHalfLineC2 GiantVortex.RightTail
namespace GiantVortex.Internal

private theorem eleven_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ × ℝ → E} {C : ℝ} (hC : 0 ≤ C) (ht : ContDiffOn ℝ 2 T disk)
    (hd : ∀ t ∈ disk, ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 → ‖d1 T t u‖ ≤ C)
    (z : ℝ × ℝ) (hz : z ∈ disk) : ‖T z - T 0‖ ≤ C * ‖z‖ := by
  have hm (t) (h : t ∈ disk) : ‖fderiv ℝ T t‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hC fun u hu => hd t h u hu.le
  have hr := disk_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun t h => (ht.contDiffAt (disk_open.mem_nhds h)).differentiableAt (by norm_num))
    hm zero_mem_disk hz
  simpa only [sub_zero] using hr

-- Apply the uniform first variation estimate of Lemma 8.5 on the segment from 0 to z.
private theorem eleven_planar (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (b : ℝ) (hb : 0 < b) :
    ∃ B K₁ : ℝ, 0 < B ∧ 1 ≤ K₁ ∧
    ∀ K : Ioi (0 : ℝ), K₁ ≤ (K : ℝ) → ∀ β ∈ J,
    ∀ a : ℝ × ℝ, ∀ T : ℝ × ℝ → ExteriorC2Space β K,
    chartOn β K none a b T → ∀ z ∈ disk, ‖T z - T 0‖ ≤ B * ‖z‖ := by
  obtain ⟨hρ,hgap⟩ := margin_spec J hJ
  obtain ⟨c,hc,hop⟩ := comparison_operators (margin J) hρ
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨K₁,hK₁,hs⟩ := comparison_cutoff hρ (show 0 ≤ b+20*c by positivity) hc'
  refine ⟨4*c,K₁,by positivity,hK₁,?_⟩
  intro K hk β hβ a T ht z hz
  have hK := hK₁.trans hk
  have hg := hgap β hβ
  obtain ⟨L,V,hl,hv,ho⟩ := hop β K none hK hg (fun _ h => nomatch h) (fun _ h => nomatch h)
  obtain ⟨S,hS,hsmall,_⟩ := comparison_source hρ hc' hb hg hK (le_refl 1) (hs K hk)
  have he := chart_solves hb hS hl hv ht
  exact eleven_disk (by positivity : 0 ≤ 4*c) ht.1
    (fun _ h _ hu => (crude_first hsmall hc ho.1 ho.2 he h hu).1) z hz

end GiantVortex.Internal
end

public section
open Set GiantVortex.PairedHalfLineC2 GiantVortex.RightTail
namespace GiantVortex.Internal

-- Bound the physical parameter by comparing the two radial traces to
-- the same planar base trace. The inverse estimate is on the radial chart.
private theorem eleven_amplitude {β : Ioo (0 : ℝ) 4} {k : Ioi (0 : ℝ)}
    {R C D : ℝ}
    {F T : ℝ × ℝ → ExteriorC2Space β k} (hbase : basePoint T)
    (hctrl : parameterControl F) (hcmp : compared R C F T)
    {z : ℝ × ℝ} (hz : z ∈ disk) (Φ Γ : ℝ → ℝ)
    (ht : ![Φ k, Γ k, deriv Φ k, deriv Γ k] = traceMap F z)
    (hw : |Φ k - (interfaceOrbit β).1 k| ≤ D/R ∧
          |Γ k - (interfaceOrbit β).2 k| ≤ D/R ∧
          |deriv Φ k - deriv (interfaceOrbit β).1 k| ≤ D/R ∧
          |deriv Γ k - deriv (interfaceOrbit β).2 k| ≤ D/R) :
    ‖z‖ ≤ controlConstant k * (D+C) / R := by
  have h₁ : ‖traceMap F z - traceMap T 0‖ ≤ D/R := by
    rw [← ht, show traceMap T 0 = _ from hbase.2]
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    fin_cases i
    · exact (Real.norm_eq_abs _).trans_le hw.1
    · exact (Real.norm_eq_abs _).trans_le hw.2.1
    · exact (Real.norm_eq_abs _).trans_le hw.2.2.1
    · exact (Real.norm_eq_abs _).trans_le hw.2.2.2
  obtain ⟨hl,he,_⟩ := hcmp.2 0 zero_mem_disk
  have h₂ : ‖traceMap T 0 - traceMap F 0‖ ≤ C/R := by
    rw [norm_sub_rev]
    exact he.trans hl
  have hz' := (hctrl.1 z hz 0 zero_mem_disk).1
  rw [sub_zero] at hz'
  have ha := dist_triangle (traceMap F z) (traceMap T 0) (traceMap F 0)
  simp only [dist_eq_norm] at ha
  refine hz'.trans ((mul_le_mul_of_nonneg_left (ha.trans (add_le_add h₁ h₂))
    (controlConstant_pos k).le).trans_eq ?_)
  ring

-- Identify the jet of the fixed point with the ordinary derivatives,
-- even at the left endpoint of the right ray.
private theorem eleven_radial_jet {β : Ioo (0 : ℝ) 4} {k : Ioi (0 : ℝ)}
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V)
    (v : ExteriorC2Space β k) :
    let G := fun t => (n : ℝ)/(R+t) * U.2 (R+t)
    let H := fun t => 1 - U.1 (R+t)
    (∀ y : Ici (k : ℝ), fieldG v 0 y = G y ∧ fieldH v 0 y = H y) →
    ∀ y : Ici (k : ℝ), fieldG v 1 y = deriv G y ∧ fieldH v 1 y = deriv H y := by
  intro G H hv y
  have he (t : ℝ) (ht : t ∈ Ici (k : ℝ)) :=
    RadialExterior.physical_translated_equations (R := R) (y := t) hn hU hmin
      (add_pos hR (k.property.trans_le ht))
  refine ⟨fieldG_succ_eq_of_hasDerivWithinAt v 0 (f := G) (fp := deriv G)
    (fun x => (hv x).1) ?_ y,fieldH_succ_eq_of_hasDerivWithinAt v 0 (f := H) (fp := deriv H)
    (fun x => (hv x).2) ?_ y⟩
  · exact fun t ht => ((he t ht).1.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
  · exact fun t ht => ((he t ht).2.1.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

section ElevenRightFirst
open RightTail PairedHalfLineC2

-- For y - K ≤ R the fraction gives the linear bound. Beyond R,
-- use saturation and the remaining exponential decay.
private theorem eleven_saturation {ρ K R y : ℝ} (hρ : 0 < ρ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hy : K ≤ y) : weight R K y ≤ Real.exp (ρ * y) / ρ / R :=
  have hr := zero_lt_one.trans_le hR
  have hk := zero_le_one.trans hK
  have hn : 1 + y - K ≤ y :=
    sub_le_iff_le_add.mpr ((add_le_add_left hK y).trans_eq (add_comm _ _))
  have near (h : y - K ≤ R) : weight R K y = (1 + y - K) / (R + K) :=
    min_eq_left ((div_le_one (add_pos_of_pos_of_nonneg hr hk)).mpr
      ((add_sub_assoc _ _ _).trans_le ((add_le_add hK h).trans_eq (add_comm _ _))))
  have hw : weight R K y ≤ y / R :=
    (le_total (y - K) R).elim
      (fun h => (near h).trans_le
        ((div_le_div_of_nonneg_right hn (add_nonneg hr.le hk)).trans
          (div_le_div_of_nonneg_left (hk.trans hy) hr (le_add_of_nonneg_right hk))))
      (fun h => (min_le_right _ _).trans ((one_le_div hr).mpr (h.trans (sub_le_self _ hk))))
  hw.trans (div_le_div_of_nonneg_right ((le_div_iff₀' hρ).mpr
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) hr.le)

private theorem eleven_same_parameter {ρ q C K R y t : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hK : 1 ≤ K) (hR : 1 ≤ R) (hy : K ≤ y)
    (hq : ρ + ρ ≤ q) (ht : Real.exp (q * y) * |t| ≤ C * weight R K y) :
    |t| ≤ C / ρ / R * Real.exp (-ρ * y) :=
  have hy₀ := zero_le_one.trans (hK.trans hy)
  have he : Real.exp (ρ * y) ≤ Real.exp (q * y) * Real.exp (-ρ * y) :=
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hq hy₀])).trans_eq
      (Real.exp_add (q * y) (-ρ * y))
  (mul_le_mul_iff_right₀ (Real.exp_pos (q * y))).mp (calc
    _ ≤ C * (Real.exp (ρ * y) / ρ / R) :=
      ht.trans (mul_le_mul_of_nonneg_left (eleven_saturation hρ hK hR hy) hC.le)
    _ ≤ C * (Real.exp (q * y) * Real.exp (-ρ * y) / ρ / R) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right he hρ.le) (zero_le_one.trans hR)) hC.le
    _ = _ := by ring)

private theorem eleven_right_first (ρ C B b : ℝ) (hρ : 0 < ρ) (hC : 0 < C) (hB : 0 < B) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ (β : Ioo (0 : ℝ) 4) (K : Ioi (0 : ℝ)) (R : ℝ),
      4 * ρ < min (Real.sqrt (2 * (β : ℝ))) (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (K : ℝ) → 1 ≤ R →
      ∀ u v w : ExteriorC2Space β K, wNorm R (u - v) ≤ C → ‖v - w‖ ≤ B/R →
      ‖u‖ ≤ b/2 → ‖w‖ ≤ b/2 →
      ∀ j : Fin 3, ∀ x : Ici (K : ℝ),
        let e := Real.exp (-ρ * (x : ℝ))
        |fieldG u j x - fieldG w j x| ≤ A/R * e ∧
        |fieldH u j x - fieldH w j x| ≤ A/R * e ∧
        |fieldG u j x| ≤ b * e ∧ |fieldH u j x| ≤ b * e ∧
        |fieldG w j x| ≤ b * e ∧ |fieldH w j x| ≤ b * e :=
  ⟨C / ρ + B, add_pos (div_pos hC hρ) hB, fun β K R hg hK hR u v w huv hvw hu hw j x =>
    let e := Real.exp (-ρ * (x : ℝ))
    have hx : (K : ℝ) ≤ (x : ℝ) := x.property
    have hx₀ := K.property.le.trans hx
    have hρ₂ : ρ + ρ ≤ 4 * ρ := by linarith only [hρ]
    have hμ := hρ₂.trans (lt_min_iff.mp hg).1.le
    have hm : ρ + ρ ≤ Real.sqrt 2 := by linarith only [hμ, hρ₂, (lt_min_iff.mp hg).2]
    have hs : sizeAt (u - v) j x ≤ C * weight R K x :=
      (sizeAt_le hK hR (u - v) j x).trans (mul_le_mul_of_nonneg_right huv
        (le_min (div_nonneg (sub_nonneg.mpr (hx.trans (le_add_of_nonneg_left zero_le_one)))
          (add_nonneg (zero_le_one.trans hR) K.property.le)) zero_le_one))
    have hG : |fieldG (u - v) j x| ≤ C / ρ / R * e :=
      eleven_same_parameter hρ hC hK hR hx hm
        ((le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans hs)
    have hH : |fieldH (u - v) j x| ≤ C / ρ / R * e :=
      eleven_same_parameter hρ hC hK hR hx hμ
        ((le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans hs)
    have hpair (z : ExteriorC2Space β K) {D : ℝ} (hz : ‖z‖ ≤ D) :
        |fieldG z j x| ≤ D * e ∧ |fieldH z j x| ≤ D * e :=
      have decay {q : ℝ} (hq : ρ + ρ ≤ q) : ‖z‖ * Real.exp (-q * (x : ℝ)) ≤ D * e :=
        mul_le_mul hz (ExteriorPolynomial.cutoff_decay_mono hx₀
          ((le_add_of_nonneg_right hρ.le).trans hq)) (Real.exp_pos _).le ((norm_nonneg _).trans hz)
      ⟨(fieldG_abs_le_exp z j x).trans (decay hm), (fieldH_abs_le_exp z j x).trans (decay hμ)⟩
    have hv := hpair (v - w) hvw
    have hsum {r s t : ℝ} (h₁ : |r - s| ≤ C / ρ / R * e) (h₂ : |s - t| ≤ B / R * e) :
        |r - t| ≤ (C / ρ + B) / R * e :=
      (abs_sub_le r s t).trans ((add_le_add h₁ h₂).trans_eq
        ((add_mul _ _ _).symm.trans (congrArg (· * e) (add_div _ _ _).symm)))
    have h₁ := exterior_fields_sub u v j x
    have h₂ := exterior_fields_sub v w j x
    have hsmall := hpair u (hu.trans (half_le_self hb.le))
    ⟨hsum ((congrArg abs h₁.1.symm).trans_le hG) ((congrArg abs h₂.1.symm).trans_le hv.1),
      hsum ((congrArg abs h₁.2.symm).trans_le hH) ((congrArg abs h₂.2.symm).trans_le hv.2),
      hsmall.1, hsmall.2, hpair w (hw.trans (half_le_self hb.le))⟩⟩

end ElevenRightFirst

end GiantVortex.Internal
end

public section

open MeasureTheory Set Filter
namespace GiantVortex.Internal
section RightSystem

open RightTailCanonicalInput

-- The closed ball includes the coupling, so the same constant works for every β.
private theorem eleven_right_lipschitz (F : ℝ × ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (β : Ioo (0 : ℝ) 4) (G H g h d : ℝ),
      |G| ≤ b → |H| ≤ b → |g| ≤ b → |h| ≤ b → |G - g| ≤ d → |H - h| ≤ d →
      |(F (β, G, H)).1 - (F (β, g, h)).1| ≤ L * d ∧
      |(F (β, G, H)).2 - (F (β, g, h)).2| ≤ L * d :=
  let B := max 4 b
  let ⟨L, hL⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ × ℝ × ℝ) B) (isCompact_closedBall _ _)
  ⟨L, L.coe_nonneg, fun β G H g h d hG hH hg hh hdG hdH =>
    have hβ : |(β : ℝ)| ≤ B :=
      (abs_of_pos β.property.1).le.trans (β.property.2.le.trans (le_max_left _ _))
    have hm : ∀ u v : ℝ, |u| ≤ b → |v| ≤ b →
        ((β : ℝ), u, v) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) B :=
      fun u v hu hv => by
        simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using
          max_le hβ ((max_le hu hv).trans (le_max_right 4 b))
    have hd : dist ((β : ℝ), G, H) ((β : ℝ), g, h) ≤ d :=
      dist_prod_same_left.le.trans (by
        simpa only [Prod.dist_eq, Real.dist_eq] using max_le hdG hdH)
    have h := (hL.dist_le_mul _ (hm G H hG hH) _ (hm g h hg hh)).trans
      (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
    by simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using h⟩

private theorem eleven_right_second (ρ A b : ℝ) (hρ : 0 < ρ) (hA : 0 < A) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Ioo (0 : ℝ) 4) (R y : ℝ), 1 ≤ R → 0 ≤ y →
      ∀ n : ℕ, 1 ≤ n → ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
      (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        let G := fun t => (n : ℝ)/(R+t) * U.2 (R+t)
        let H := fun t => 1 - U.1 (R+t)
        let g := (interfaceOrbit β).2
        let h := fun t => 1 - (interfaceOrbit β).1 t
        let e := Real.exp (-ρ * y)
        |G y - g y| ≤ A/R * e → |H y - h y| ≤ A/R * e →
        |G y| ≤ b * e → |H y| ≤ b * e → |g y| ≤ b * e → |h y| ≤ b * e →
        |deriv G y| ≤ b * e → |deriv H y| ≤ b * e →
        |deriv (deriv G) y - deriv (deriv g) y| + |deriv (deriv H) y - deriv (deriv h) y| ≤ C/R * e := by
  -- Combine each linear mass term with its polynomial forcing.
  let F := fun x : ℝ × ℝ × ℝ =>
    (2 * x.2.1 + (-4 * x.2.2 + 2 * x.2.2 ^ 2) * x.2.1,
     2 * x.1 * x.2.2 +
       (x.2.1 ^ 2 - 3 * x.1 * x.2.2 + x.1 * x.2.2 ^ 2) * x.2.2 - x.2.1 ^ 2)
  have hF : ContDiff ℝ 1 F := by fun_prop
  obtain ⟨L, hL, hlip⟩ := eleven_right_lipschitz F hF b
  refine ⟨2 * (L * A) + 3 * b, add_pos_of_nonneg_of_pos
    (mul_nonneg zero_le_two (mul_nonneg hL hA.le)) (mul_pos (by norm_num) hb), ?_⟩
  intro β R y hR hy n hn U hU hmin G H g h e hΔG hΔH hG hH hg hh hG' hH'
  have heg : deriv (deriv g) y = (F (β, g y, h y)).1 := by
    simpa only [Real.sq_sqrt zero_le_two, qGauge, eta] using gauge_scalar_equation β y
  have heh : deriv (deriv h) y = (F (β, g y, h y)).2 := by
    rw [show h = eta β from rfl, defect_scalar_equation,
      Real.sq_sqrt (mul_nonneg zero_le_two β.property.1.le), qDefect]
  have hR₀ := zero_lt_one.trans_le hR
  have hu : R ≤ R + y := le_add_of_nonneg_right hy
  obtain ⟨_, _, heG, heH⟩ :=
    RadialExterior.physical_translated_equations hn hU hmin (hR₀.trans_le hu)
  have hdG : deriv (deriv G) y - deriv (deriv g) y =
      ((F (β, G y, H y)).1 - (F (β, g y, h y)).1) - deriv G y / (R + y) +
        G y / (R + y) ^ 2 :=
    (congrArg₂ (· - ·) heG heg).trans (by ring)
  have hdH : deriv (deriv H) y - deriv (deriv h) y =
      ((F (β, G y, H y)).2 - (F (β, g y, h y)).2) - deriv H y / (R + y) :=
    (congrArg₂ (· - ·) heH heh).trans (by ring)
  have hbe : b * e ≤ b := mul_le_of_le_one_right hb.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) hy))
  have hs := hlip β _ _ _ _ _ (hG.trans hbe) (hH.trans hbe)
    (hg.trans hbe) (hh.trans hbe) hΔG hΔH
  have hcurv : ∀ a q : ℝ, |a| ≤ b * e → R ≤ q → |a / q| ≤ b / R * e :=
    fun a q ha hq => by
      simpa only [abs_div, abs_of_pos (hR₀.trans_le hq), div_mul_eq_mul_div] using
        div_le_div₀ ((abs_nonneg _).trans ha) ha hR₀ hq
  have hu₂ : R ≤ (R + y) ^ 2 := hu.trans (le_self_pow₀ (hR.trans hu) (by decide))
  rw [hdG, hdH]
  calc
    _ ≤ (L * (A / R * e) + b / R * e + b / R * e) +
        (L * (A / R * e) + b / R * e) :=
      add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add hs.1 (hcurv _ _ hG' hu)))
          (hcurv _ _ hG hu₂)))
        ((abs_sub _ _).trans (add_le_add hs.2 (hcurv _ _ hH' hu)))
    _ = _ := by ring

end RightSystem
end GiantVortex.Internal
end

public section
namespace GiantVortex.Internal

private theorem eleven_finish {a b c d f g A C R e : ℝ} (ha : a ≤ A/R * e)
    (hb : b ≤ A/R * e) (hf : f ≤ A/R * e) (hg : g ≤ A/R * e)
    (hc : c+d ≤ C/R * e) :
    a + b + c + (f + g + d) ≤ (4*A+C)/R * e := by
  calc
    _ ≤ 4 * (A/R * e) + C/R * e := by linarith only [ha,hb,hf,hg,hc]
    _ = _ := by ring

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem right_quant_tail_propagation_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
            let H := fun y => 1 - U.1 (R + y)
            let g := (interfaceOrbit β).2
            let h := fun y => 1 - (interfaceOrbit β).1 y
            ∀ y : ℝ, K ≤ y →
              |Γ y - g y| + |deriv Γ y - deriv g y| + |deriv (deriv Γ) y - deriv (deriv g) y| +
              (|H y - h y| + |deriv H y - deriv h y| + |deriv (deriv H) y - deriv (deriv h) y|)
                ≤ C / R * Real.exp (-c * y) :=
by
  intro J hJ ho
  -- Keep the exact compared charts and their physical matching from Lemma 8.5.
  obtain ⟨hρ,hgap⟩ := RightTail.margin_spec J hJ
  let ρ := RightTail.margin J
  obtain ⟨Y,D,Np,hNp,_L,hphys⟩ := RightTail.physical_trace_at_shift J hJ
  obtain ⟨G₀,H₀,hpos,_,_,hr,ha⟩ := RightTail.exists_canonical_control
  obtain ⟨b,hb,hD,K₀,hK₀,_,_,h⟩ := ha J hJ D
  obtain ⟨B,K₁,hB,hK₁,hplan⟩ := eleven_planar J hJ b hb
  refine ⟨max K₀ (max K₁ (Y:ℝ)),ρ,hK₀.trans (le_max_left _ _),hρ,?_⟩
  intro K hK
  obtain ⟨hk₀,hrest⟩ := max_le_iff.mp hK
  obtain ⟨hk₁,hy⟩ := max_le_iff.mp hrest
  have hk := hK₁.trans hk₁
  let k : Ioi (0 : ℝ) := ⟨K,zero_lt_one.trans_le hk⟩
  obtain ⟨C,hC,_,_,Nc,_hNc,hc⟩ := h k hk₀
  obtain ⟨W,hW,Nw,_hNw,hwindow⟩ := eleven_window J hJ ho K hk
  let M := RightTail.controlConstant k * (W+C)
  have hM : 0 < M := mul_pos (RightTail.controlConstant_pos k) (add_pos hW hC)
  obtain ⟨A,hA,hfirst⟩ := eleven_right_first ρ C (B*M) b hρ hC (mul_pos hB hM) hb
  obtain ⟨S,hS,hsecond⟩ := eleven_right_second ρ A b hρ hA hb
  refine ⟨4*A+S,by positivity,max Np (max Nc Nw),hNp.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Γ H g h₀
  obtain ⟨np,ncw⟩ := max_le_iff.mp hn
  obtain ⟨nc,nw⟩ := max_le_iff.mp ncw
  obtain ⟨hR,hw⟩ := hwindow β hβ n nw U hU hmin
  obtain ⟨T,ht,hbase,_,_,_,_,_,_,hrad⟩ := hc β hβ
  obtain ⟨_,F,hf,hcmp,hcontrol,_⟩ := hrad n nc U hU hmin
  obtain ⟨u,v,_,_,_,hz,_,hmatch,hdata⟩ := hphys k hy β hβ n np U hU hmin
    (G₀ β) (H₀ β) b (RightTail.limits_of_ratios (hpos β) (hr β)) hD.le F hf
  let z := (u - G₀ β,v - H₀ β)
  let Φ := fun t => U.1 (R+t)
  have hzrate : ‖z‖ ≤ M/R := eleven_amplitude hbase hcontrol hcmp hz Φ Γ hdata
    (hw K ⟨by linarith only [hk],le_rfl⟩)
  -- First change the equation at fixed amplitude, then move the planar amplitude.
  have hdisp : ‖T z - T 0‖ ≤ B*M/R := by
    refine (hplan k hk₁ β hβ _ T ht z hz).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hzrate hB.le
  have hjets := hfirst β k R (hgap β hβ) hk hR (F z) (T z) (T 0)
    (hcmp.1 z hz).1 hdisp (hf.2.2 z hz).1 (ht.2.2 0 RightTail.zero_mem_disk).1
  have hn₁ := (show 1 ≤ 2 by decide).trans (hNp.trans np)
  have hjet := eleven_radial_jet (zero_lt_one.trans_le hR) hn₁ hU hmin (F z) hmatch
  intro y hKy
  let x : Ici (k : ℝ) := ⟨y,hKy⟩
  have h₀x := hjets 0 x
  have h₁x := hjets 1 x
  have hp₀ : PairedHalfLineC2.fieldG (F z) 0 x = Γ y ∧
      PairedHalfLineC2.fieldH (F z) 0 x = H y := hmatch x
  have hp₁ : PairedHalfLineC2.fieldG (F z) 1 x = deriv Γ y ∧
      PairedHalfLineC2.fieldH (F z) 1 x = deriv H y := hjet x
  obtain ⟨hg₀,hh₀,hg₁,hh₁⟩ := hbase.1 x
  have hdef : PairedHalfLineC2.fieldH (T 0) 1 x = deriv h₀ y := by
    dsimp only [h₀]
    rw [deriv_const_sub]
    exact hh₁
  rw [hp₀.1,hp₀.2,hg₀,hh₀] at h₀x
  rw [hp₁.1,hp₁.2,hg₁,hdef] at h₁x
  obtain ⟨hdg,hdh,hg,hh,hgp,hhp⟩ := h₀x
  obtain ⟨hdg',hdh',hgy,hhy,_,_⟩ := h₁x
  -- Subtract the actual differential equations for the last two terms.
  have h₂ := hsecond β R y hR ((zero_le_one.trans hk).trans hKy) n hn₁ U hU hmin
    hdg hdh hg hh hgp hhp hgy hhy
  exact eleven_finish hdg hdg' hdh hdh' h₂

end GiantVortex.Internal
end
