module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.Frozen.NonlinearLeftTraceChartV1
import GiantVortex.Frozen.PreliminaryRadiusLocalizationV1
import GiantVortex.PhysicalChartComparisonUniform
import GiantVortex.FiniteChartEquationAdapters
import GiantVortex.PhysicalMagneticComparisonJet
import Mathlib.Tactic.NormNum
import GiantVortex.Frozen.FixedWindowQuantRateV1
import GiantVortex.IntervalH2Representatives
import GiantVortex.EuclideanPairCalculus
import GiantVortex.RadialRadiusThreshold
import GiantVortex.RadialTranslationDerivatives
import GiantVortex.RadialMinimizerRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import GiantVortex.EmptyCoreDefectPolynomialBounds
import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import GiantVortex.RadialUniformRadiusEventually
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import GiantVortex.HalfLineGaussianWeightPositivity
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import GiantVortex.HalfLineJetDerivativeIdentification
import GiantVortex.HalfLineWeightedJetTrace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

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
  obtain ⟨C, hC, N, hN, hgraph⟩ := fixed_window_quant_rate J hJ ho K hk₀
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
  obtain ⟨V, he₀, he₁, hV⟩ := hgraph β hβ n hn₀ U hU hmin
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
open Set Filter
namespace GiantVortex.Internal

-- At a fixed K the relative interval has a uniform positive half-width.
private theorem eleven_width (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (K q B D : ℝ) (hq : 0 < q) :
    ∃ N : ℕ, ∃ hN : 2 ≤ N, ∀ β ∈ J, ∀ n : ℕ, ∀ hn : N ≤ n,
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
      ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
        D ≤ R ∧ B / R ≤ q * (interfaceOrbit β).1 (-K) := by
  have hc : Continuous (fun β : J => (interfaceOrbit β.val).1 (-K)) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ.closure).comp
      (continuous_id.prodMk continuous_const)
  have hc' : ContinuousOn (fun β : Ioo (0 : ℝ) 4 => (interfaceOrbit β).1 (-K)) J :=
    continuousOn_iff_continuous_domRestrict.mpr hc
  obtain ⟨m, hm, hlu⟩ := hJ.exists_forall_le' hc'
    (fun β _ => ((interfaceOrbit_characterization β).2.1 (-K)).1)
  obtain ⟨N, hN, hr⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (eventually_ge_atTop (max D (B / (q * m))))
  refine ⟨N,hN,?_⟩
  intro β hβ n hn U hU hmin R
  have hR : 0 < R :=
    ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin R).mpr rfl).1
  obtain ⟨hd,hb⟩ := max_le_iff.mp (hr β hβ n hn U hU hmin)
  refine ⟨hd,le_trans ?_ (mul_le_mul_of_nonneg_left (hlu β hβ) hq.le)⟩
  apply (div_le_iff₀ hR).mpr
  rw [mul_comm]
  exact (div_le_iff₀ (mul_pos hq hm)).mp hb

private theorem eleven_defect {R η D : ℝ} {β : Ioo (0 : ℝ) 4} {n : ℕ}
    (hR : 1 ≤ R) (hD : 0 < D) (hDR : D ≤ R) (hη : 0 ≤ η) (hηR : η ≤ R/2)
    (hs : |2 * (n : ℝ) / R^2 - Real.sqrt β| ≤ D/R) :
    let P := fun t => (n : ℝ)/(R-t) - n*(R-t)/R^2 - Real.sqrt β * t
    deriv P η = (n : ℝ)/(R-η)^2 + n/R^2 - Real.sqrt β ∧
      |P η| + (1+η)⁻¹ * |deriv P η| ≤ (2*D+20)/R * (1+η)^2 := by
  intro P
  have hr := zero_lt_one.trans_le hR
  have hu : 0 < R - η := by linarith only [hr,hηR]
  have der : deriv P η = (n : ℝ)/(R-η)^2 + n/R^2 - Real.sqrt β := by
    have d := (EmptyCore.gauge_hasDerivAt n R η hu.ne').fun_sub
      ((hasDerivAt_id' η).const_mul (Real.sqrt β))
    simpa only [mul_one] using d.deriv
  refine ⟨der,?_⟩
  rw [der]
  have hb : Real.sqrt β ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    linarith only [β.property.2]⟩
  have hq : (n : ℝ)/R^2 ≤ 2 := by
    have h := (le_abs_self _).trans (hs.trans ((div_le_one hr).mpr hDR))
    rw [mul_div_assoc] at h
    linarith only [hb,h]
  have hx := EmptyCore.gauge_affine_defect_polynomial_bound
    (Nat.cast_nonneg n) hr hD.le hη hηR hq hs
  have hy := EmptyCore.gauge_jet_affine_defect_polynomial_bound
    (Nat.cast_nonneg n) hr hD.le hη hηR hq hs
  have hw : (1+η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right hη)
  have hy' := (mul_le_of_le_one_left (abs_nonneg _) hw).trans hy
  have ht : 1+η ≤ (1+η)^2 := by nlinarith only [hη,sq_nonneg η]
  refine (add_le_add hx (hy'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) hr.le))).trans_eq ?_
  ring

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

section ElevenGaussian

private theorem eleven_enlarge {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (A L₀ : ℝ) :
    ∃ L : ℝ, A ≤ L ∧ L₀ ≤ L ∧ 0 < L ∧ 1 + c * A^2 < a * L^2 :=
  let t : ℝ := (1 + c * A^2) / a
  have ht : 0 < t :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (sq_nonneg A))) ha
  (exists_gt (max (max A L₀) (Real.sqrt t))).elim fun L hL =>
    have hAB : max A L₀ ≤ L := (le_max_left _ _).trans hL.le
    have hs : Real.sqrt t < L := (le_max_right _ _).trans_lt hL
    ⟨L, (le_max_left _ _).trans hAB, (le_max_right _ _).trans hAB,
      (Real.sqrt_pos.mpr ht).trans hs, (div_lt_iff₀' ha).mp (Real.lt_sq_of_sqrt_lt hs)⟩

private theorem eleven_absorb {a c b A L K R E D P B δ : ℝ}
    (hK : 1 ≤ K) (haK : -1 < K) (hR : 1 ≤ R) (ha : 0 < a) (hc : 0 < c)
    (hcb : c ≤ b) (hL : 0 < L) (hgap : 1 + c * A^2 < a * L^2)
    (hE : 0 < E) (hD : 0 < D) (hP : 0 < P) (hB : 0 < B) (hd : δ ≤ B/R)
    (x : Ici K) (hx : (x : ℝ) ≤ A * Real.sqrt (Real.log R)) :
    let W := HalfLineGaussian.weight haK b 2 x
    E * Real.exp (-a * (L * Real.sqrt (Real.log R))^2) + D/R * W + 2 * (P * W) * δ ≤
      (E + (D + 2*P*B)*Real.exp (b * K^2)) / R * (1 + (x : ℝ))^2 * Real.exp (-c * (x : ℝ)^2) :=
  let W := HalfLineGaussian.weight haK b 2 x
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have ht := Real.log_nonneg hR
  have hx0 : 0 ≤ (x : ℝ) := (zero_le_one.trans hK).trans x.property
  have hx2 : (x : ℝ)^2 ≤ A^2 * Real.log R :=
    (pow_le_pow_left₀ hx0 hx 2).trans_eq (by rw [mul_pow, Real.sq_sqrt ht])
  have hg : (1 + c * A^2) * Real.log R ≤ a * (L * Real.sqrt (Real.log R))^2 :=
    (mul_le_mul hgap.le (Real.sq_sqrt ht).symm.le ht (mul_pos ha (pow_pos hL 2)).le).trans_eq
      (by rw [mul_pow, mul_assoc])
  have hex : -a * (L * Real.sqrt (Real.log R))^2 ≤ -c * (x : ℝ)^2 - Real.log R :=
    by linarith only [hg, mul_le_mul_of_nonneg_left hx2 hc.le]
  have htail : Real.exp (-a * (L * Real.sqrt (Real.log R))^2) ≤
      (1 + (x : ℝ))^2 * (Real.exp (-c * (x : ℝ)^2) / R) :=
    calc
      _ ≤ Real.exp (-c * (x : ℝ)^2 - Real.log R) := Real.exp_le_exp.mpr hex
      _ = Real.exp (-c * (x : ℝ)^2) / R := by rw [Real.exp_sub, Real.exp_log hRp]
      _ ≤ _ := le_mul_of_one_le_left (div_nonneg (Real.exp_pos _).le hRp.le)
        (one_le_pow₀ (le_add_of_nonneg_right hx0))
  have hew : -b * ((x : ℝ)^2 - K^2) ≤ b * K^2 + -c * (x : ℝ)^2 :=
    by linarith only [mul_le_mul_of_nonneg_right hcb (sq_nonneg (x : ℝ))]
  have hw : W ≤ (1 + (x : ℝ))^2 * (Real.exp (b * K^2) * Real.exp (-c * (x : ℝ)^2)) :=
    calc
      W = (1 + (x : ℝ))^2 * Real.exp (-b * ((x : ℝ)^2 - K^2)) :=
        congrArg (· * Real.exp (-b * ((x : ℝ)^2 - K^2))) (Real.rpow_two _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr hew).trans_eq (Real.exp_add _ _)) (sq_nonneg _)
  have hw0 : 0 < W := HalfLineGaussian.weight_pos haK b 2 x
  have hδ := mul_le_mul_of_nonneg_left hd (mul_pos two_pos (mul_pos hP hw0)).le
  have hcoef := div_nonneg (add_pos hD (mul_pos (mul_pos two_pos hP) hB)).le hRp.le
  calc
    _ ≤ E * ((1 + (x : ℝ))^2 * (Real.exp (-c * (x : ℝ)^2) / R)) +
        D/R * W + 2 * (P * W) * (B/R) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left htail hE.le) le_rfl) hδ
    _ = E * ((1 + (x : ℝ))^2 * (Real.exp (-c * (x : ℝ)^2) / R)) +
        (D + 2*P*B)/R * W := by ring
    _ ≤ E * ((1 + (x : ℝ))^2 * (Real.exp (-c * (x : ℝ)^2) / R)) +
        (D + 2*P*B)/R * ((1 + (x : ℝ))^2 * (Real.exp (b * K^2) * Real.exp (-c * (x : ℝ)^2))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hcoef)
    _ = _ := by ring

end ElevenGaussian
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

section ElevenPhase

private theorem eleven_phase_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z dZ : ℝ → E} {I : Set ℝ} {a S B : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hS : S ∈ I)
    (hZ : ∀ t ∈ I, HasDerivWithinAt Z (dZ t) I t)
    (L : E →L[ℝ] ℝ) (hL : ∀ t ∈ I, |L (dZ t)| ≤ B) :
    |L (Z S) - L (Z a)| ≤ B * |S - a| :=
  have hd : ∀ t ∈ I, HasDerivWithinAt (L ∘ Z) (L (dZ t)) I t :=
    fun t ht => L.hasFDerivAt.comp_hasDerivWithinAt t (hZ t ht)
  have hb : ∀ t ∈ I, ‖L (dZ t)‖ ≤ B :=
    fun t ht => (Real.norm_eq_abs _).trans_le (hL t ht)
  by simpa only [Function.comp_apply, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hI ha hS

private theorem eleven_phase_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z dZ : ℝ → E} {I : Set ℝ} {a S B r : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hS : S ∈ I)
    (hZ : ∀ t ∈ I, HasDerivWithinAt Z (dZ t) I t) (hr : 0 ≤ r)
    (L V : E →L[ℝ] ℝ) (hL : ∀ t ∈ I, |L (dZ t)| ≤ B)
    (hV : ∀ t ∈ I, r * |V (dZ t)| ≤ B) :
    |L (Z S) - L (Z a)| + r * |V (Z S) - V (Z a)| ≤ 2 * B * |S - a| :=
  have hw : ∀ t ∈ I, |(r • V) (dZ t)| ≤ B := by
    simpa only [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr] using hV
  have h := add_le_add (eleven_phase_mvt hI ha hS hZ L hL)
    (eleven_phase_mvt hI ha hS hZ (r • V) hw)
  by simpa only [smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hr,
    two_mul, add_mul] using h

private theorem eleven_phase_fin {Z dZ : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a S B r : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hS : S ∈ I)
    (hZ : ∀ t ∈ I, HasDerivWithinAt Z (dZ t) I t) (hr : 0 ≤ r)
    (hB : ∀ t ∈ I, |dZ t 0| + |dZ t 1| + r * (|dZ t 2| + |dZ t 3|) ≤ B) :
    |Z S 0 - Z a 0| + r * |Z S 2 - Z a 2| ≤ 2 * B * |S - a| ∧
    |Z S 1 - Z a 1| + r * |Z S 3 - Z a 3| ≤ 2 * B * |S - a| := by
  have hval (t : ℝ) (ht : t ∈ I) :=
    le_of_add_le_of_nonneg_left (hB t ht) (mul_nonneg hr (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hvel (t : ℝ) (ht : t ∈ I) :=
    le_of_add_le_of_nonneg_right (hB t ht) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  exact ⟨eleven_phase_pair hI ha hS hZ hr
    (ContinuousLinearMap.proj 0) (ContinuousLinearMap.proj 2)
    (fun t ht => le_of_add_le_of_nonneg_left (hval t ht) (abs_nonneg _))
    (fun t ht => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hr).trans
      (hvel t ht)),
    eleven_phase_pair hI ha hS hZ hr
    (ContinuousLinearMap.proj 1) (ContinuousLinearMap.proj 3)
    (fun t ht => le_of_add_le_of_nonneg_right (hval t ht) (abs_nonneg _))
    (fun t ht => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hr).trans
      (hvel t ht))⟩

private theorem eleven_phase_jet {K : ℝ} {w v : C(Ici K, ℝ)}
    {Z dZ : ℝ → WithLp 1 (HalfLineC1.Jet K w v × HalfLineC1.Jet K w v)}
    {I : Set ℝ} {a S B r : ℝ} (x : Ici K)
    (hI : Convex ℝ I) (ha : a ∈ I) (hS : S ∈ I)
    (hZ : ∀ t ∈ I, HasDerivWithinAt Z (dZ t) I t) (hr : 0 ≤ r)
    (hB : ∀ t ∈ I, |HalfLineC1.value (dZ t).fst x| + |HalfLineC1.value (dZ t).snd x| +
      r * (|HalfLineC1.velocity (dZ t).fst x| + |HalfLineC1.velocity (dZ t).snd x|) ≤ B) :
    |HalfLineC1.value (Z S).fst x - HalfLineC1.value (Z a).fst x| +
      r * |HalfLineC1.velocity (Z S).fst x - HalfLineC1.velocity (Z a).fst x| ≤ 2 * B * |S - a| ∧
    |HalfLineC1.value (Z S).snd x - HalfLineC1.value (Z a).snd x| +
      r * |HalfLineC1.velocity (Z S).snd x - HalfLineC1.velocity (Z a).snd x| ≤ 2 * B * |S - a| := by
  -- The left Cauchy map packages both valueCLM evaluations and both negated velocities.
  let T := HalfLineC1.leftTraceCLM (w0 := w) (w1 := v) x
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun y => T (Z y)) (T (dZ t)) I t :=
    fun t ht => HalfLineC1.hasDerivWithinAt_leftTrace x (hZ t ht)
  have hb : ∀ t ∈ I, |T (dZ t) 0| + |T (dZ t) 1| +
      r * (|T (dZ t) 2| + |T (dZ t) 3|) ≤ B := by
    simpa only [T, HalfLineC1.leftTraceCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, abs_neg] using hB
  simpa only [T, HalfLineC1.leftTraceCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, neg_sub_neg,
    abs_sub_comm] using eleven_phase_fin hI ha hS hd hr hb

private theorem eleven_phase {K : ℝ} (hK : 1 ≤ K) {w v : C(Ici K, ℝ)}
    (β : Ioo (0 : ℝ) 4) (q S : ℝ) (hq : 0 < q)
    (Z dZ : ℝ → WithLp 1 (HalfLineC1.Jet K w v × HalfLineC1.Jet K w v))
    (x : Ici K) (B : ℝ)
    (hS : |S - (interfaceOrbit β).1 (-K)| ≤ q * (interfaceOrbit β).1 (-K)) :
    let a := (interfaceOrbit β).1 (-K)
    let I := {t : ℝ | |t - a| ≤ q * a}
    let b := Real.sqrt (β : ℝ)
    let f := fun t => (interfaceOrbit β).1 (-t)
    let g := fun t => (interfaceOrbit β).2 (-t)
    let r := (1 + (x : ℝ))⁻¹
    (∀ t ∈ I, HasDerivWithinAt Z (dZ t) I t) →
    (∀ t ∈ I, |HalfLineC1.value (dZ t).fst x| + |HalfLineC1.value (dZ t).snd x| +
      r * (|HalfLineC1.velocity (dZ t).fst x| + |HalfLineC1.velocity (dZ t).snd x|) ≤ B) →
    (∀ y : Ici K, HalfLineC1.value (Z a).fst y = f y ∧
      b * y + HalfLineC1.value (Z a).snd y = g y) →
    |HalfLineC1.value (Z S).fst x - f x| + r * |HalfLineC1.velocity (Z S).fst x - deriv f x| ≤
      2 * B * |S - a| ∧
    |b * x + HalfLineC1.value (Z S).snd x - g x| +
      r * |b + HalfLineC1.velocity (Z S).snd x - deriv g x| ≤ 2 * B * |S - a| := by
  intro a I b f g r hZ hB hphase
  have hI : Convex ℝ I := by
    simpa only [Metric.closedBall, Real.dist_eq] using convex_closedBall a (q * a)
  have ha : a ∈ I := by
    simpa only [I, mem_ofPred_eq, sub_self, abs_zero] using
      (mul_pos hq ((interfaceOrbit_characterization β).2.1 (-K)).1).le
  have hr : 0 ≤ r :=
    inv_nonneg.mpr (add_nonneg zero_le_one ((zero_le_one.trans hK).trans x.property))
  have hs : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hf : Differentiable ℝ f := (hs.1.differentiable (by decide)).comp differentiable_id.neg
  have hg : Differentiable ℝ g := (hs.2.1.differentiable (by decide)).comp differentiable_id.neg
  have hdf : HalfLineC1.velocity (Z a).fst x = deriv f x :=
    HalfLineC1.velocity_eq_of_value (Z a).fst (f := f) (fp := deriv f)
      (fun y => (hphase y).1) (fun y _ => (hf y).hasDerivAt.hasDerivWithinAt) x
  have hdg : HalfLineC1.velocity (Z a).snd x = deriv g x - b :=
    HalfLineC1.velocity_eq_of_value (Z a).snd (f := fun y => g y - b * y)
      (fp := fun y => deriv g y - b) (fun y => eq_sub_of_add_eq' (hphase y).2)
      (fun y _ => ((hg y).hasDerivAt.fun_sub (hasDerivAt_const_mul b)).hasDerivWithinAt) x
  rw [← (hphase x).1, ← hdf, ← (hphase x).2, ← eq_sub_iff_add_eq'.mp hdg,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  exact eleven_phase_jet x hI ha (show S ∈ I from hS) hZ hr hB

end ElevenPhase

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal
section ElevenChain

-- The explicit correction belongs to the comparison at equal phase.
private theorem eleven_chain {w a b c d u v s t p q e f g : ℝ} (hw : 0 ≤ w)
    (h₁ : |a - b| + w * |u - v| ≤ e)
    (h₂ : |b - c - p| + w * |v - s - q| ≤ f)
    (h₃ : |c - d| + w * |s - t| ≤ g) :
    |a - d - p| + w * |u - t - q| ≤ e + f + g := by
  have tri (x y z r k : ℝ) :
      |x - r - k| ≤ |x - y| + |y - z - k| + |z - r| := by
    rw [show x - r - k = (x - y) + (y - z - k) + (z - r) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (add_le_add (tri a b c d p) (mul_le_mul_of_nonneg_left (tri u v s t q) hw)).trans ?_
  calc
    _ = (|a - b| + w * |u - v|) + (|b - c - p| + w * |v - s - q|) +
        (|c - d| + w * |s - t|) := by ring
    _ ≤ e + f + g := add_le_add (add_le_add h₁ h₂) h₃

private theorem eleven_scalar_chain {w a b c d u v s t e f g : ℝ} (hw : 0 ≤ w)
    (h₁ : |a - b| + w * |u - v| ≤ e)
    (h₂ : |b - c| + w * |v - s| ≤ f)
    (h₃ : |c - d| + w * |s - t| ≤ g) :
    |a - d| + w * |u - t| ≤ e + f + g := by
  simpa only [sub_zero] using
    eleven_chain (p := 0) (q := 0) (f := f) hw h₁ (by simpa only [sub_zero] using h₂) h₃

private theorem eleven_sum {w a b u v p q E F : ℝ} (hw : 0 ≤ w)
    (h₁ : |a - b - p| + w * |u - v - q| ≤ E)
    (h₂ : |p| + w * |q| ≤ F) :
    |a - b| + w * |u - v| ≤ E + F := by
  have tri (x z : ℝ) : |x| ≤ |x - z| + |z| := by
    simpa only [sub_add_cancel] using abs_add_le (x - z) z
  refine (add_le_add (tri (a - b) p) (mul_le_mul_of_nonneg_left (tri (u - v) q) hw)).trans ?_
  rw [mul_add, add_add_add_comm]
  exact add_le_add h₁ h₂

private theorem eleven_loss {R c E D η : ℝ} (hr : 0 < R) (hc : 0 < c)
    (he : 0 < E) (hd : 0 < D) :
    E / R * (1 + η)^2 * Real.exp (-c * η^2) ≤ (E + D) / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
    E / R * (1 + η)^2 * Real.exp (-c * η^2) + D / R * (1 + η)^2 ≤
      (E + D) / R * (1 + η)^2 := by
  constructor
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hd.le) hr.le) (sq_nonneg _))
      (Real.exp_pos _).le
  · have hx : Real.exp (-c * η^2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    rw [add_div, add_mul]
    exact add_le_add (mul_le_of_le_one_right (mul_nonneg (div_nonneg he.le hr.le) (sq_nonneg _)) hx)
      le_rfl

end ElevenChain
end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem left_quant_tail_propagation_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧
      ∀ A K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            let Φ := fun η => U.1 (R - η)
            let Γ := fun η => (n : ℝ) / (R - η) * U.2 (R - η)
            let f := fun η => (interfaceOrbit β).1 (-η)
            let g := fun η => (interfaceOrbit β).2 (-η)
            let P := fun η => (n : ℝ) / (R - η) - n * (R - η) / R^2 - Real.sqrt β * η
            ∀ η ∈ Icc K (A * Real.sqrt (Real.log R)),
              η < R ∧
              |Φ η - f η| + (1 + η)⁻¹ * |deriv Φ η - deriv f η|
                ≤ C / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
              |Γ η - g η - P η| + (1 + η)⁻¹ * |deriv Γ η - deriv g η - deriv P η|
                ≤ C / R * (1 + η)^2 * Real.exp (-c * η^2) ∧
              |Γ η - g η| + (1 + η)⁻¹ * |deriv Γ η - deriv g η|
                ≤ C / R * (1 + η)^2 :=
by
  intro J hJ ho
  -- Use the exponent p = 2 in the chart construction and keep its original ball.
  have hp : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨Kc,hKc,Lc,hLc,q,b,d,ε,hq,_hq1,hd,hdb,hε,hchart⟩ :=
    nonlinear_left_trace_chart J hJ ho 2 hp
  obtain ⟨Km,_hKm,Lm,a,_hLm,ha,hcompare⟩ :=
    RadialCore.exists_uniform_physical_chart_comparison J hJ 2 b ε hp (hd.trans hdb) hε
  let c := min a d / 2
  have hc : 0 < c := half_pos (lt_min ha hd)
  have hcd : c ≤ d := (half_le_self (le_of_lt (lt_min ha hd))).trans (min_le_right _ _)
  refine ⟨max Kc Km,c,hKc.trans (le_max_left _ _),hc,?_⟩
  intro A K hK
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hK
  have hk := hKc.trans hk₁
  have haK : -1 < K := by linarith only [hk]
  obtain ⟨Z,dZ,hlim,_hcont,_hdcont,hphase,hfinite⟩ := hchart K hk₁
  -- Obtain the limiting derivative bound before enlarging the window.
  obtain ⟨_,P₀,_,hP₀,_,_,hparam,_⟩ := hfinite Lc le_rfl
  obtain ⟨B,hB,Nw,hNw,hwindow⟩ := eleven_window J hJ ho K hk
  obtain ⟨D,hD,Nd,_hNd,hsl⟩ := preliminary_radius_localization J hJ ho
  obtain ⟨Nt,_hNt,hwidth⟩ := eleven_width J hJ K q B D hq
  obtain ⟨L,hAL,hL₀,hL,hgap⟩ := eleven_enlarge ha hc A (max Lc Lm)
  obtain ⟨hlc,hlm⟩ := max_le_iff.mp hL₀
  obtain ⟨Ccmp,_,hcmp,_,Nc,_hNc,_,hfiniteL⟩ := hfinite L hlc
  obtain ⟨Cerr,herr,hcomparison⟩ := hcompare K hk₂
  obtain ⟨Nm,_hNm,hphysical⟩ := hcomparison L hlm
  let E₀ := Cerr + (Ccmp + 2 * P₀ * B) * Real.exp (d * K^2)
  have he : 0 < E₀ := by unfold E₀; positivity
  have hcorr : 0 < 2*D+20 := by positivity
  refine ⟨E₀ + (2*D+20),add_pos he hcorr,max Nw (max Nd (max Nt (max Nc Nm))),
    hNw.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Φ Γ f g P
  obtain ⟨nw,hr₁⟩ := max_le_iff.mp hn
  obtain ⟨nd,hr₂⟩ := max_le_iff.mp hr₁
  obtain ⟨nt,hr₃⟩ := max_le_iff.mp hr₂
  obtain ⟨nc,nm⟩ := max_le_iff.mp hr₃
  obtain ⟨hR,hw⟩ := hwindow β hβ n nw U hU hmin
  obtain ⟨hDR,hwidthK⟩ := hwidth β hβ n nt U hU hmin
  have hδ : |Φ K - f K| ≤ B/R := by
    simpa only [Φ,f,sub_eq_add_neg] using
      (hw (-K) ⟨le_rfl,by linarith only [hk]⟩).1
  have hS : |Φ K - f K| ≤ q * f K := hδ.trans hwidthK
  let j : J := ⟨β,hβ⟩
  let T := L * Real.sqrt (Real.log R)
  let Γ₀ := fun x => (n : ℝ)/(R-x) - n*(R-x)/R^2
  let Γ₀p := fun x => (n : ℝ)/(R-x)^2 + n/R^2
  -- Apply the physical estimate of Lemma 10.8 to the very member
  -- compared in Lemma 10.6, using its frame and terminal conditions.
  obtain ⟨hKT,hTR,hgeom,F,G,hDK,_hpos,hregular,r,rp,hrep,hODE,
    Y,_hYC,hsol,_ht⟩ := hfiniteL j n nc U hU hmin
  obtain ⟨_,_,_,_,hcomp⟩ := hphysical β hβ n nm U hU hmin
  obtain ⟨hball,hleft,⟨v,u,hchartRep,hchartEq⟩,hW,hH,hHp⟩ :=
    (hsol (Φ K) hS).1
  have heq := NonlinearLeft.chart_equations_of_representatives hKT.le hTR
    (Y (Φ K)).1 (Y (Φ K)).2 v u hchartRep hchartEq
  have hpoint := hcomp F G hDK
    ⟨r,rp,hrep,fun x => ⟨by simpa only [(hrep x).2] using (hODE x).1, (hODE x).2⟩⟩
    hregular (Y (Φ K)).1 (Y (Φ K)).2 hball hleft
    (fun x => (heq x).1) (fun x => (heq x).2)
    (by
      change (Real.sqrt (R - T) * IntervalC1.value (Y (Φ K)).1 ⟨T, hKT.le, le_rfl⟩) *
        G ⟨T, hKT.le, hTR⟩ -
        (Real.sqrt (R - T) * IntervalC1.velocity (Y (Φ K)).1 ⟨T, hKT.le, le_rfl⟩ -
          IntervalC1.value (Y (Φ K)).1 ⟨T, hKT.le, le_rfl⟩ / (2 * Real.sqrt (R - T))) *
        F ⟨T, hKT.le, hTR⟩ = 0
      rw [← (hrep ⟨T, hKT.le, hTR⟩).1, ← (hrep ⟨T, hKT.le, hTR⟩).2]
      exact hW)
    hH hHp
  intro η hη
  have hηT : η ≤ T := hη.2.trans (mul_le_mul_of_nonneg_right hAL (Real.sqrt_nonneg _))
  have hηR := hηT.trans_lt hTR
  have hη₀ : 0 ≤ η := (zero_le_one.trans hk).trans hη.1
  have hη₂ : η ≤ R/2 := by linarith only [hηT,hgeom]
  let x : Icc K T := ⟨η,hη.1,hηT⟩
  let y : Ici K := ⟨η,hη.1⟩
  have hmag := RadialCore.physical_magnetic_first_jet_difference
    ((by decide : 1 ≤ 2).trans (hNw.trans nw)) hU hmin hηR
    (IntervalC1.value (Y (Φ K)).2 x) (IntervalC1.velocity (Y (Φ K)).2 x)
  have hfirst : |Γ η - (Γ₀ η + IntervalC1.value (Y (Φ K)).2 x)| + (1 + η)⁻¹ *
      |deriv Γ η - (Γ₀p η + IntervalC1.velocity (Y (Φ K)).2 x)| ≤
        Cerr * Real.exp (-a * T^2) := by
    rw [hmag.1,hmag.2]
    exact (hpoint x).2
  obtain ⟨hmidS,hmidG⟩ := (hsol (Φ K) hS).2.2.2 x
  obtain ⟨hlastS,hlastG⟩ := eleven_phase hk β q (Φ K) hq (Z j) (dZ j) y
    (P₀ * HalfLineGaussian.weight haK d 2 y) hS
    (fun t ht => ((hlim j).2.2 t ht).2.1)
    (fun t ht => hparam j t ht y) (hphase j).1
  have hscale := eleven_absorb hk haK hR ha hc hcd hL hgap herr hcmp hP₀ hB hδ y hη.2
  have hw₀ : 0 ≤ (1+η)⁻¹ := by positivity
  have hscalar := (eleven_scalar_chain hw₀ (hpoint x).1 hmidS hlastS).trans hscale
  have hgauge := (eleven_chain hw₀ hfirst hmidG hlastG).trans hscale
  obtain ⟨hPp,hP⟩ := eleven_defect hR hD hDR hη₀ hη₂ (hsl β hβ n nd U hU hmin).2
  have hcorrected :
      |Γ η - g η - P η| + (1+η)⁻¹ * |deriv Γ η - deriv g η - deriv P η| ≤
        E₀/R * (1+η)^2 * Real.exp (-c * η^2) := by
    rw [hPp]
    exact hgauge
  obtain ⟨hup,hadd⟩ := eleven_loss (η := η) (zero_lt_one.trans_le hR) hc he hcorr
  exact ⟨hηR,hscalar.trans hup,hcorrected.trans hup,
    (eleven_sum hw₀ hcorrected hP).trans hadd⟩

end GiantVortex.Internal
end
