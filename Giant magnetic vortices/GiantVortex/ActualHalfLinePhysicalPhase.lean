module

public import GiantVortex.InterfaceHalfLineSmallBall
public import GiantVortex.InterfaceHalfLineBoundary
public import GiantVortex.HalfLineIntegralUniqueness
public import GiantVortex.HalfLineGaussianRateInclusion
public import GiantVortex.HalfLineNonlinearBoundaryCharacterization
public import GiantVortex.ActualScalarGaussianBoundsWeber
public import GiantVortex.NonlinearLeftCommonConstants

/-! Physical-phase agreement for every supplied strong-space solution.
Uniqueness is used in an auxiliary weaker Gaussian space, preserving the
original chart, its strong weight and all of its comparison witnesses. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

set_option backward.isDefEq.respectTransparency false in
theorem exists_uniform_physical_phase_agreement
    (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J)
    {c p ε : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ K₀ : ℝ, ∃ hK₀ : 1 ≤ K₀, ∀ K : ℝ, ∀ hK : K₀ ≤ K,
      let ha : -1 < K := by linarith only [hK₀,hK]
      let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
        (HalfLineGaussian.derivativeWeight ha c p)
      ∀ β ∈ J, ∀ φ g : E,
        ‖φ‖+‖g‖ ≤ ε*(1+K)^(-p) →
        HalfLineC1.value φ ⟨K,le_rfl⟩ = (interfaceOrbit β).1 (-K) →
        (∃ v q : ℝ → ℝ,
          (∀ x : Ici K, v x = HalfLineC1.velocity φ x ∧
            q x = Real.sqrt (β:ℝ)+HalfLineC1.velocity g x) ∧
          ∀ x : Ici K,
            HasDerivWithinAt v (((Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x)^2-(β:ℝ))*
              HalfLineC1.value φ x+(β:ℝ)*(HalfLineC1.value φ x)^3) (Ici K) (x:ℝ) ∧
            HasDerivWithinAt q (2*(Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x)*
              (HalfLineC1.value φ x)^2) (Ici K) (x:ℝ)) →
        ∀ x : Ici K,
          HalfLineC1.value φ x = (interfaceOrbit β).1 (-(x:ℝ)) ∧
          Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x = (interfaceOrbit β).2 (-(x:ℝ)) ∧
          HalfLineC1.velocity φ x = -deriv (interfaceOrbit β).1 (-(x:ℝ)) ∧
          Real.sqrt (β:ℝ)+HalfLineC1.velocity g x = -deriv (interfaceOrbit β).2 (-(x:ℝ)) := by
  obtain ⟨a,ha,hphysical⟩ := exists_uniform_reflected_orbit_small_ball J hJ hp
  obtain ⟨Kphys,hKphys,hphys⟩ := hphysical ε hε
  obtain ⟨m,hm,_hmβ,B,hB,Kmodel,_hKmodel,hmodel⟩ :=
    ActualScalarGaussianBounds.exists_weber_estimates J hJ
  let cw := min c (min a (m/16))
  have hcw : 0 < cw := lt_min hc (lt_min ha (div_pos hm (by norm_num)))
  have hcwc : cw ≤ c := min_le_left _ _
  have hcwa : cw ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hcwm : 2*cw ≤ m/8 := by
    have h := (min_le_right c (min a (m/16))).trans (min_le_right a (m/16))
    linarith only [h]
  let Kbase := max 4 (max Kphys Kmodel)
  obtain ⟨L,hL,_h1L,hLs,hLm,hconstants⟩ :=
    exists_common_nonlinear_constants (p := p) J hJ hcw zero_lt_one hB.le
      (show 4 ≤ Kbase from le_max_left _ _)
  obtain ⟨K₀,hK₀,hbase,hcutoff⟩ := hconstants ε hε
  refine ⟨K₀,(by norm_num : (1:ℝ) ≤ 4).trans hK₀,?_⟩
  intro K hK hKa E β hβ φ g hnorm hφK hODE
  have hK1 : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 4).trans (hK₀.trans hK)
  have hphysK : Kphys ≤ K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hbase.trans hK)
  have hmodelK : Kmodel ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hbase.trans hK)
  obtain ⟨hcutq,hlarge,_hphase⟩ := hcutoff K hK
  have hcut : p ≤ cw/2*K^2 := (by linarith : p ≤ p+2).trans hcutq
  obtain ⟨d,dp,_hdc,_hdpc,hdK,hdlim,hdmodel,hratio0⟩ := hmodel K hmodelK β hβ
  have hd := fun x hx => (hdmodel x hx).2.1.hasDerivWithinAt (s := Ici K)
  have hdp := fun x hx => (hdmodel x hx).2.2.1.hasDerivWithinAt (s := Ici K)
  have hpos := fun x hx => (hdmodel x hx).1
  have hjet := fun x hx => (hdmodel x hx).2.2.2.2
  have hratio : ∀ x ∈ Ici K, ∀ t ∈ Ici x,
      d t/d x ≤ Real.exp (-(2*cw)*(t^2-x^2)) := fun x hx t ht =>
    (hratio0 x hx t ht).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono hcwm
      ((zero_le_one.trans hK1).trans hx) ht)
  obtain ⟨I,hI,hIn⟩ := HalfLineGaussian.exists_rate_inclusion (p := p) (zero_le_one.trans hK1) hcwc
  have hIv (z : E) : HalfLineC1.value (I z) = HalfLineC1.value z :=
    ContinuousMap.ext (fun x => (hI z x).1)
  have hIp (z : E) : HalfLineC1.velocity (I z) = HalfLineC1.velocity z :=
    ContinuousMap.ext (fun x => (hI z x).2)
  obtain ⟨φp,gp,hcoords,hpn⟩ := hphys cw hcwa K hphysK β hβ
  let G : C(Ici K,ℝ) := ⟨fun x => Real.sqrt (β:ℝ)*(x:ℝ),
    continuous_const.mul continuous_subtype_val⟩
  have hG : ∀ x : Ici K, |G x| ≤ 6*(1+(x:ℝ)) := by
    intro x
    have hx : 0 ≤ (x:ℝ) := (zero_le_one.trans hK1).trans x.property
    have hs : Real.sqrt (β:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr
      ⟨by norm_num,by nlinarith only [β.property.2]⟩
    exact (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx)).trans_le
      ((mul_le_mul_of_nonneg_right hs hx).trans (by linarith only [hx]))
  have hz := (halfLine_integral_iff_nonlinear_boundary (C := (interfaceOrbit β).1 (-K))
    hK1 hcw hp hcut hB.le β.property.1 β.property.2.le hd hdp hdK hpos hdlim hratio hjet
    (I φ) (I g)).mpr
      ⟨by rw [hIv]; exact hφK,by simpa only [hIv,hIp] using hODE,
        (HalfLineGaussian.jet_limits hKa hcw hp (I φ)).1,
        (HalfLineGaussian.jet_limits hKa hcw hp (I g)).1,
        (HalfLineGaussian.jet_limits hKa hcw hp (I g)).2⟩
  have hu := (halfLine_integral_iff_nonlinear_boundary (C := (interfaceOrbit β).1 (-K))
    hK1 hcw hp hcut hB.le β.property.1 β.property.2.le hd hdp hdK hpos hdlim hratio hjet
    φp gp).mpr (reflected_orbit_boundary hKa hcw hp β φp gp hcoords)
  have heq := halfLine_integral_unique hK1 hcw hp hcut hB.le (by norm_num)
    ((abs_of_pos β.property.1).trans_le β.property.2.le) hε.le hL.le hLs hLm hlarge
    hd hdp hdK hpos hratio hjet G hG
    (WithLp.toLp 1 (I φ,I g)) (WithLp.toLp 1 (φp,gp))
    (by rw [WithLp.prod_norm_eq_of_L1]; exact (add_le_add (hIn φ) (hIn g)).trans hnorm)
    (by rw [WithLp.prod_norm_eq_of_L1]; exact hpn) hz hu
  have hφeq : I φ = φp := congrArg WithLp.fst heq
  have hgeq : I g = gp := congrArg WithLp.snd heq
  intro x
  have hvφ : HalfLineC1.value φ x = HalfLineC1.value φp x :=
    (hI φ x).1.symm.trans (congrArg (fun z => HalfLineC1.value z x) hφeq)
  have hvg : HalfLineC1.value g x = HalfLineC1.value gp x :=
    (hI g x).1.symm.trans (congrArg (fun z => HalfLineC1.value z x) hgeq)
  have hpφ : HalfLineC1.velocity φ x = HalfLineC1.velocity φp x :=
    (hI φ x).2.symm.trans (congrArg (fun z => HalfLineC1.velocity z x) hφeq)
  have hpg : HalfLineC1.velocity g x = HalfLineC1.velocity gp x :=
    (hI g x).2.symm.trans (congrArg (fun z => HalfLineC1.velocity z x) hgeq)
  refine ⟨hvφ.trans (hcoords x).1,?_,hpφ.trans (hcoords x).2.1,?_⟩
  · rw [hvg,(hcoords x).2.2.1]
    ring
  · rw [hpg,(hcoords x).2.2.2]
    ring

end GiantVortex.NonlinearLeft
end
