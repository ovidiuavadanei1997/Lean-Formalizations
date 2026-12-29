module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.InterfaceRightDataV1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.Frozen.RightTailManifoldV1
import GiantVortex.RightTangentDerivative
import GiantVortex.RightComparisonMaps
import GiantVortex.RightComparisonSmall
import GiantVortex.RightControlSegment
import GiantVortex.ExteriorBesselPolynomialSources
import GiantVortex.ProjectedTaylorBound
import GiantVortex.UniformVanishingSequence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary 10.10. Bound the Taylor remainder of the planar chart,
project its trace increment, then transfer to the physical radial trace. -/

public section
open Set Filter GiantVortex.PairedHalfLineC2 GiantVortex.RightTail
open scoped Topology
namespace GiantVortex.Internal

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

/-- In the original four coordinates, the linear part of evaluation
at the positive cutoff has norm at most one. -/
private theorem right_state_increment (u v : ExteriorC2Space β K) :
    ‖variationState u ⟨K,le_rfl⟩ - variationState v ⟨K,le_rfl⟩‖ ≤ ‖u-v‖ := by
  let x : Ici (K:ℝ) := ⟨K,le_rfl⟩
  have he {a r : ℝ} (h : |Real.exp (Real.sqrt r * (x:ℝ)) * a| ≤ ‖u-v‖) :
      ‖a‖ ≤ ‖u-v‖ := by
    rw [abs_mul,Real.abs_exp] at h
    exact (Real.norm_eq_abs a).le.trans ((le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg _) K.property.le))).trans h)
  have hg (j : Fin 3) := he (ExteriorPolynomial.scaled_field_differences_le_norm u v j x).1
  have hh (j : Fin 3) := he (ExteriorPolynomial.scaled_field_differences_le_norm u v j x).2
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  fin_cases i
  · exact (congrArg norm (neg_sub_neg _ _)).le.trans ((norm_sub_rev _ _).le.trans (hh 0))
  · exact hg 0
  · exact (congrArg norm (neg_sub_neg _ _)).le.trans ((norm_sub_rev _ _).le.trans (hh 1))
  · exact hg 1

/-- Uniform second variation in the tail space gives a quadratic error
for the physical trace. The mean value bounds use convex subsets of the disk. -/
private theorem right_quadratic_of_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ × ℝ → E} {T : ℝ × ℝ → Fin 4 → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hu : ContDiffOn ℝ 2 U disk)
    (ht : ContDiffOn ℝ 2 T disk)
    (heval : ∀ t ∈ disk, ∀ k, ‖(fderiv ℝ T t - fderiv ℝ T 0) k‖ ≤ ‖d1 U t k - d1 U 0 k‖)
    (h₂ : ∀ t ∈ disk, ∀ h k, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → ‖d2 U t h k‖ ≤ A)
    (z : ℝ × ℝ) (hz : z ∈ disk) :
    ‖T z - T 0 - fderiv ℝ T 0 z‖ ≤ A * ‖z‖ * ‖z‖ := by
  have hd (t) (h : t ∈ disk) := hu.contDiffAt (disk_open.mem_nhds h)
  have hm (t) (h : t ∈ disk) : ‖fderiv ℝ (fderiv ℝ U) t‖ ≤ A := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hA fun k hk =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hA fun j hj => ?_
    rw [← second_direction (hd t h)]
    exact h₂ t h j k hj.le hk.le
  have hl (t) (h : t ∈ disk) : ‖fderiv ℝ U t - fderiv ℝ U 0‖ ≤ A * ‖t‖ := by
    have hr := disk_convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => ((hd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) hm zero_mem_disk h
    simpa only [sub_zero] using hr
  let B := disk ∩ Metric.closedBall (0 : ℝ × ℝ) ‖z‖
  have hb : Convex ℝ B := disk_convex.inter (convex_closedBall _ _)
  have hb₀ : (0 : ℝ × ℝ) ∈ B := ⟨zero_mem_disk, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hbz : z ∈ B := ⟨hz,mem_closedBall_zero_iff.mpr le_rfl⟩
  have he (t) (h : t ∈ B) : ‖fderiv ℝ T t - fderiv ℝ T 0‖ ≤ A * ‖z‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hA (norm_nonneg _))
    intro k hk
    refine (heval t h.1 k).trans ?_
    have hr := (fderiv ℝ U t - fderiv ℝ U 0).le_of_opNorm_le (hl t h.1) k
    rw [hk,mul_one] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp h.2) hA)
  have hr := hb.norm_image_sub_le_of_norm_fderiv_le'
    (fun t h => (ht.contDiffAt (disk_open.mem_nhds h.1)).differentiableAt (by norm_num))
    he hb₀ hbz
  simpa only [sub_zero] using hr

/-- Use the individual second derivative estimate from the proof of Lemma 8.5
on any planar member satisfying the fixed point equation in its stated ball. -/
private theorem right_planar_taylor (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J)
    (b : ℝ) (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∃ K₁ : ℝ, 1 ≤ K₁ ∧
    ∀ K : Ioi (0 : ℝ), K₁ ≤ (K:ℝ) → ∀ β ∈ J,
    ∀ (a : ℝ × ℝ) (U : ℝ × ℝ → ExteriorC2Space β K),
      ContDiffOn ℝ 2 U disk → ContDiffOn ℝ 2 (fun t => cauchyTrace (U t)) disk →
      (∀ t ∈ disk, ‖U t‖ ≤ b ∧ volterra none (a+t) (U t) (U t)) →
      ∀ z ∈ disk, let T := fun t => cauchyTrace (U t)
                  ‖T z - T 0 - fderiv ℝ T 0 z‖ ≤ B * ‖z‖ * ‖z‖ := by
  obtain ⟨hρ,hgap⟩ := margin_spec J hJ
  obtain ⟨c,hc,hop⟩ := comparison_operators (margin J) hρ
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨K₁,hK₁,hs⟩ := comparison_cutoff hρ (show 0 ≤ b+20*c by positivity) hc'
  refine ⟨4*c,by positivity,K₁,hK₁,?_⟩
  intro K hk β hβ a U hu ht hf z hz
  have hK := hK₁.trans hk
  have hg := hgap β hβ
  obtain ⟨L,V,hl,hv,ho⟩ := hop β K none hK hg (fun _ h => nomatch h) (fun _ h => nomatch h)
  -- The unweighted source bound is independent of the auxiliary comparison weight.
  obtain ⟨S,hS,hsmall,_⟩ := comparison_source hρ hc' hb hg hK (le_refl 1) (hs K hk)
  have he := solve_from_volterra hS hl hv hu hf
  refine right_quadratic_of_second (by positivity : 0 ≤ 4*c) hu ht ?_ ?_ z hz
  · intro t h k
    rw [sub_apply,derivative_trace hu h,derivative_trace hu zero_mem_disk]
    exact right_state_increment _ _
  · intro t h j k hj hk'
    exact (crude_second hsmall hc ho.1 ho.2 he h hj hk').1

/-- The convergence thresholds of Lemma 8.5 are common to every coupling
and every minimizer. Choose the modulus before specializing either. -/
private theorem right_amplitude_modulus (L : Ioi (0 : ℝ) → ℕ) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∃ M : ℕ, ∀ n, M ≤ n → δ n ≤ 1 ∧ ∀ z : ℝ × ℝ,
        (∀ e : Ioi (0:ℝ), L e ≤ n → |z.1| + |z.2| < (e:ℝ)) → ‖z‖ ≤ δ n := by
  let P := fun (n : ℕ) (s : ℝ) => ∀ z : ℝ × ℝ,
    (∀ e : Ioi (0:ℝ), L e ≤ n → |z.1| + |z.2| < (e:ℝ)) → ‖z‖ ≤ s
  obtain ⟨δ,hn,ht,hp⟩ := UniformVanishing.exists_nonneg_tendsto_zero_eventually P
    (fun _ _ _ _ hed he z hz => (he z hz).trans hed) (by
      intro d hd
      filter_upwards [eventually_ge_atTop (L ⟨d,hd⟩)] with n h
      intro z hz
      refine le_trans ?_ (hz ⟨d,hd⟩ h).le
      rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((ht.eventually
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))).and hp)
  exact ⟨δ,hn,ht,M,fun n h => ⟨(hM n h).1.le,(hM n h).2⟩⟩

private theorem right_parameter_at_zero {D : ℝ} (T : ℝ × ℝ → Fin 4 → ℝ) (z : ℝ × ℝ)
    (h : Real.sqrt ((z.1-(0:ℝ × ℝ).1)^2 + (z.2-(0:ℝ × ℝ).2)^2) ≤
      D * Real.sqrt (∑ i, (T z i - T 0 i)^2)) :
    ‖z‖ ≤ D * ‖(WithLp.toLp 2 (T z - T 0) : EuclideanSpace ℝ (Fin 4))‖ := by
  have he : ‖z‖ ≤ Real.sqrt (z.1^2 + z.2^2) := (Prod.norm_def z).le.trans <| max_le
    ((Real.norm_eq_abs z.1).le.trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
    ((Real.norm_eq_abs z.2).le.trans (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))
  apply he.trans
  simpa only [Prod.fst_zero,Prod.snd_zero,sub_zero,EuclideanSpace.norm_eq,WithLp.ofLp_toLp,
    Real.norm_eq_abs,sq_abs,Pi.sub_apply] using h

/-- The derivative vector belongs to the Jacobi plane. Normalize it by
the Euclidean length of the planar increment to apply the same projection
estimate as for the left endpoint. -/
private theorem right_planar_distance {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (S : Set E) {p v : E} {z : ℝ × ℝ} {D B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hD : 0 ≤ D) (hv : v ∈ S)
    (hp : ‖z‖ ≤ D*‖A p‖) (hz : ‖z‖ ≤ d) (hr : ‖p-v‖ ≤ B*‖z‖*‖z‖) :
    Metric.infDist (A p) (A '' S) ≤ (‖A‖*(B*d*D))*‖A p‖ := by
  by_cases h0 : ‖A p‖ = 0
  · have hz0 : ‖z‖ = 0 := le_antisymm (hp.trans_eq (by rw [h0,mul_zero])) (norm_nonneg _)
    have hr0 : ‖p-v‖ ≤ 0 := hr.trans_eq (by rw [hz0,mul_zero])
    have hpv := sub_eq_zero.mp (norm_le_zero_iff.mp hr0)
    refine (Metric.infDist_le_dist_of_mem (mem_image_of_mem A hv)).trans ?_
    rw [hpv,dist_self]
    positivity
  let w := ‖A p‖⁻¹ • v
  have he : ‖A p‖ • w = v := smul_inv_smul₀ h0 v
  have ht : ‖p - 0 - ‖A p‖ • w‖ ≤ B*d*D*|‖A p‖| := by
    rw [he,sub_zero,abs_of_nonneg (norm_nonneg _),mul_assoc (B*d) D]
    exact hr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hz hB) hp (norm_nonneg _)
      (mul_nonneg hB hd))
  have h := projected_taylor_bound A S p 0 p w ‖A p‖ 0 (B*d*D) (by positivity)
    (by rw [he]; exact hv) (by rw [sub_zero,sub_self,norm_zero]) ht
    (abs_of_nonneg (norm_nonneg _)).le
  simpa only [mul_zero,zero_add] using h

/-- Transferring from the planar increment to the physical one costs
one comparison error in the distance and one in the parameter bound. -/
private theorem right_radial_transfer {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (S : Set E) {p x : E} {D B d C R : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hD : 0 ≤ D) (hC : 0 ≤ C) (hR : 0 < R)
    (he : ‖x-p‖ ≤ C/R)
    (hp : Metric.infDist (A p) (A '' S) ≤ (‖A‖*(B*d*D))*‖A p‖) :
    Metric.infDist (A x) (A '' S) ≤
      ((‖A‖*(B*D)+1)*(‖A‖*C)+1)/R + (‖A‖*(B*d*D))*‖A x‖ := by
  let e := ‖A‖*(B*d*D)
  let L := ‖A‖*(B*D)
  have he' : dist (A x) (A p) ≤ (‖A‖*C)/R := by
    rw [dist_eq_norm,← map_sub,mul_div_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hn : ‖A p‖ ≤ ‖A x‖ + (‖A‖*C)/R := by
    rw [add_comm,← sub_le_iff_le_add]
    rw [dist_comm,dist_eq_norm] at he'
    exact (norm_sub_norm_le _ _).trans he'
  have hsmall : e ≤ L := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hd1) hD) (norm_nonneg _)
  have hpos : 0 ≤ e := by dsimp only [e]; positivity
  calc
    Metric.infDist (A x) (A '' S) ≤ Metric.infDist (A p) (A '' S) + dist (A x) (A p) :=
      Metric.infDist_le_infDist_add_dist
    _ ≤ e * (‖A x‖ + (‖A‖*C)/R) + (‖A‖*C)/R :=
      add_le_add (hp.trans (mul_le_mul_of_nonneg_left hn hpos)) he'
    _ = ((e+1)*(‖A‖*C))/R + e*‖A x‖ := by ring
    _ ≤ ((L+1)*(‖A‖*C)+1)/R + e*‖A x‖ := by
      exact add_le_add (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (add_le_add hsmall le_rfl) (by positivity)).trans
          (le_add_of_nonneg_right zero_le_one)) hR.le) le_rfl

private theorem right_value_le {E : Type*} [NormedAddCommGroup E]
    {u v w a b c : E} {r : ℝ} (h : ‖u‖ + ‖v‖ + ‖w‖ + ‖a‖ + ‖b‖ + ‖c‖ ≤ r) :
    ‖u‖ ≤ r := by
  linarith only [h,norm_nonneg v,norm_nonneg w,norm_nonneg a,norm_nonneg b,norm_nonneg c]

/-- Corollary 10.10, with the common amplitude modulus selected prior to
the coupling and the energy minimizer. -/
theorem right_endpoint_residual_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ C : ℝ, 0 < C ∧ ∃ ε : ℕ → ℝ,
          (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∃ N : ℕ, ∃ hN : 2 ≤ N,
            ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
              ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
              ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
                let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
                let Φ : ℝ → ℝ := fun y => U.1 (R + y)
                let Γ : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
                let Cplus : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
                  Φ K - (interfaceOrbit β).1 K,
                  Γ K - (interfaceOrbit β).2 K,
                  deriv Φ K - deriv (interfaceOrbit β).1 K,
                  deriv Γ K - deriv (interfaceOrbit β).2 K]
                Metric.infDist Cplus ((WithLp.toLp 2) '' interfaceRightData β K) ≤
                  C / R + ε n * ‖Cplus‖ :=
by
  intro J hJ _
  obtain ⟨K₀,hK₀,b,hb,hmain⟩ := right_tail_manifold J hJ.closure
  obtain ⟨B,hB,K₁,hK₁,hplan⟩ := right_planar_taylor J hJ b hb
  refine ⟨max K₀ K₁, hK₀.trans (le_max_left _ _),?_⟩
  intro K hK
  obtain ⟨hk₀,hk₁⟩ := max_le_iff.mp hK
  let k : Ioi (0 : ℝ) := ⟨K,zero_lt_one.trans_le (hK₀.trans hk₀)⟩
  obtain ⟨C,D,hC,hD,N,hN,L,hall⟩ := hmain k hk₀
  obtain ⟨δ,hd,hdlim,M,hm⟩ := right_amplitude_modulus L
  let A : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap
  have hlim : Tendsto (fun n => ‖A‖*(B*δ n*D)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (((hdlim.const_mul B).mul_const D).const_mul ‖A‖)
  refine ⟨(‖A‖*(B*D)+1)*(‖A‖*C)+1,by positivity,fun n => ‖A‖*(B*δ n*D),
    fun n => mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hB.le (hd n)) hD.le),
    hlim,max N M,hN.trans (le_max_left _ _),?_⟩
  intro β hβ n hn U hU hmin R Φ Γ Cplus
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨G,H,_,_,_,_,T,hT,_,hbase,hplane,hrad⟩ := hall β hβ
  obtain ⟨F,_,hcmp,a,c,_,_,hamp,hz,_,_,hphysical⟩ := hrad n hn₁ U hU hmin
  let z := (a-G,c-H)
  let t := fun w => cauchyTrace (T w)
  let p := t z - t 0
  let x := cauchyTrace (F z) - t 0
  have hR : 0 < R :=
    ((radialMagneticRadius_characterization (hN.trans hn₁) β.property.1 hU hmin R).mpr rfl).1
  have hplus : Cplus = A x := by
    change ![Φ K, Γ K, deriv Φ K, deriv Γ K] = cauchyTrace (F z) at hphysical
    change t 0 = ![(interfaceOrbit β).1 K, (interfaceOrbit β).2 K,
      deriv (interfaceOrbit β).1 K, deriv (interfaceOrbit β).2 K] at hbase
    apply congrArg (WithLp.toLp 2)
    dsimp only [x]
    rw [← hphysical,hbase]
    ext i
    fin_cases i <;> rfl
  have hdiff : ‖x-p‖ ≤ C/R := by
    dsimp only [x,p]
    rw [sub_sub_sub_cancel_right]
    exact right_value_le (hcmp z hz)
  have htay : ‖p-fderiv ℝ t 0 z‖ ≤ B*‖z‖*‖z‖ := hplan k hk₁ β hβ (G,H) T hT.1 hT.2.1
    (fun y hy => ⟨(hT.2.2.1 y hy).1,(hT.2.2.1 y hy).2.1⟩) z hz
  have hp : ‖z‖ ≤ D * ‖A p‖ :=
    right_parameter_at_zero t z (hT.2.2.2.1 z hz 0 zero_mem_disk)
  have hv : fderiv ℝ t 0 z ∈ interfaceRightData β K := by
    rw [← hplane]
    exact Set.mem_range_self z
  have hdist := right_planar_distance A _ hB.le (hd n) hD.le hv hp ((hm n hn₂).2 z hamp) htay
  rw [hplus]
  exact right_radial_transfer A _ hB.le (hd n) (hm n hn₂).1 hD.le hC.le hR hdiff hdist

end GiantVortex.Internal
end
