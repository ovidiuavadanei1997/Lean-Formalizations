module

public import GiantVortex.HalfLineScalarBoundaryCharacterization
public import GiantVortex.HalfLineMagneticBoundaryCharacterization
public import GiantVortex.HalfLineGaussianJetLimits
public import GiantVortex.HalfLineGaussianForcing
public import GiantVortex.Frozen.InterfaceJacobiSolutionV1
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! An actual reflected Jacobi mode satisfies the linearized scalar and
magnetic Green equations. The sharp class is supplied through its genuine
weighted jet; both magnetic endpoint limits follow from that jet. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

set_option backward.isDefEq.respectTransparency false in
theorem reflected_jacobi_integral_equation {K c p B : ℝ} (β : Ioo (0:ℝ) 4)
    {d dp : ℝ → ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p)
    (hcut : p ≤ (c/2)*K^2) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Ici K, HasDerivWithinAt d (dp x) (Ici K) x)
    (hdp : ∀ x ∈ Ici K, HasDerivWithinAt dp (((β:ℝ)*x^2-β)*d x) (Ici K) x)
    (hdK : d K = 1) (hpos : ∀ x ∈ Ici K, 0 < d x) (hdlim : Tendsto d atTop (𝓝 0))
    (hratio : ∀ x ∈ Ici K, ∀ t ∈ Ici x, d t/d x ≤ Real.exp (-(2*c)*(t^2-x^2)))
    (hjet : ∀ x ∈ Ici K, |dp x| ≤ B*(1+x)*d x) :
    let ha : -1 < K := by linarith only [hK]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    ∀ φ g h k : E,
    (∀ x : Ici K, HalfLineC1.value φ x = (interfaceOrbit β).1 (-(x:ℝ)) ∧
      Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x = (interfaceOrbit β).2 (-(x:ℝ))) →
    ∀ U : (ℝ → ℝ) × (ℝ → ℝ), InterfaceJacobiSolution β U →
    (∀ x : Ici K,
      HalfLineC1.value h x = U.1 (-(x:ℝ)) ∧ HalfLineC1.velocity h x = -deriv U.1 (-(x:ℝ)) ∧
      HalfLineC1.value k x = U.2 (-(x:ℝ)) ∧ HalfLineC1.velocity k x = -deriv U.2 (-(x:ℝ))) →
    ∀ Fs Fm : Ici K →ᵇ ℝ,
    (∀ x : Ici K,
      dw x*Fs x = (2*(Real.sqrt (β:ℝ)*(x:ℝ))*HalfLineC1.value g x+(HalfLineC1.value g x)^2+
        3*(β:ℝ)*(HalfLineC1.value φ x)^2)*HalfLineC1.value h x+
        2*(Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x)*HalfLineC1.value φ x*HalfLineC1.value k x ∧
      dw x*Fm x = 4*(Real.sqrt (β:ℝ)*(x:ℝ)+HalfLineC1.value g x)*HalfLineC1.value φ x*
        HalfLineC1.value h x+2*(HalfLineC1.value φ x)^2*HalfLineC1.value k x) →
    ∀ x : Ici K,
      HalfLineC1.value h x = U.1 (-K)*d x+ScalarHalfLine.response d (companion d K)
        (HalfLineC1.extend (dw*Fs.toContinuousMap)) K x ∧
      HalfLineC1.value k x = ∫ t in Ici (x:ℝ), (t-x)*HalfLineC1.extend (dw*Fm.toContinuousMap) t := by
  intro ha w dw E φ g h k hphase U hU hcoords Fs Fm hsource
  have hbound (F : Ici K →ᵇ ℝ) : ∀ s ∈ Ici K,
      |HalfLineC1.extend (dw*F.toContinuousMap) s| ≤
        ‖F‖*((1+s)^(p+1)*Real.exp (-c*(s^2-K^2))) :=
    HalfLineGaussian.forcing_bound_extend ha (dw*F.toContinuousMap) (fun x => by
      change |dw x*F x| ≤ ‖F‖*dw x
      rw [abs_mul,abs_of_pos (HalfLineGaussian.derivativeWeight_pos ha c p x)]
      exact (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x)
        (HalfLineGaussian.derivativeWeight_pos ha c p x).le).trans_eq (mul_comm _ _))
  have hs := HalfLineC1.scalar_integral_iff_boundary (C := U.1 (-K))
    hK hc hp hcut hB (norm_nonneg Fs) β.property.1 hd hdp hdK hpos hdlim hratio hjet
    (HalfLineC1.extend (dw*Fs.toContinuousMap)).continuous.continuousOn (hbound Fs) h
  have hm := HalfLineC1.magnetic_integral_iff_boundary hK hc hcut
    (HalfLineC1.extend (dw*Fm.toContinuousMap)).continuous.continuousOn (hbound Fm) k
  have hv (x : Ici K) : HasDerivWithinAt (fun t => -deriv U.1 (-t))
      (((β:ℝ)*(x:ℝ)^2-β)*HalfLineC1.value h x+
        HalfLineC1.extend (dw*Fs.toContinuousMap) x) (Ici K) (x:ℝ) := by
    have hD : HasDerivAt (fun t => -deriv U.1 (-t)) (deriv (deriv U.1) (-(x:ℝ))) (x:ℝ) := by
      simpa only [Function.comp_def,mul_neg_one,neg_neg] using
        (((hU.1.differentiable_deriv_two (-(x:ℝ))).hasDerivAt.comp (x:ℝ)
          (hasDerivAt_id (x:ℝ)).neg).fun_neg)
    apply hD.hasDerivWithinAt.congr_deriv
    rw [hU.2.2.1,HalfLineC1.extend_coe]
    change _ = ((β:ℝ)*(x:ℝ)^2-β)*HalfLineC1.value h x+dw x*Fs x
    rw [(hsource x).1,← (hphase x).1,← (hphase x).2,← (hcoords x).1,← (hcoords x).2.2.1]
    ring_nf
    rw [Real.sq_sqrt β.property.1.le]
    ring
  have hq (x : Ici K) : HasDerivWithinAt (fun t => -deriv U.2 (-t))
      (HalfLineC1.extend (dw*Fm.toContinuousMap) x) (Ici K) (x:ℝ) := by
    have hD : HasDerivAt (fun t => -deriv U.2 (-t)) (deriv (deriv U.2) (-(x:ℝ))) (x:ℝ) := by
      simpa only [Function.comp_def,mul_neg_one,neg_neg] using
        (((hU.2.1.differentiable_deriv_two (-(x:ℝ))).hasDerivAt.comp (x:ℝ)
          (hasDerivAt_id (x:ℝ)).neg).fun_neg)
    apply hD.hasDerivWithinAt.congr_deriv
    rw [hU.2.2.2,HalfLineC1.extend_coe]
    change _ = dw x*Fm x
    rw [(hsource x).2,← (hphase x).1,← (hphase x).2,← (hcoords x).1,← (hcoords x).2.2.1]
  have hsi := hs.mpr ⟨(hcoords ⟨K,le_rfl⟩).1,
    ⟨fun t => -deriv U.1 (-t),fun x => (hcoords x).2.1.symm,hv⟩,
    (HalfLineGaussian.jet_limits ha hc hp h).1⟩
  have hmi := hm.mpr ⟨⟨fun t => -deriv U.2 (-t),fun x => (hcoords x).2.2.2.symm,hq⟩,
    (HalfLineGaussian.jet_limits ha hc hp k).1,(HalfLineGaussian.jet_limits ha hc hp k).2⟩
  exact fun x => ⟨hsi x,hmi x⟩

end GiantVortex.NonlinearLeft
end
