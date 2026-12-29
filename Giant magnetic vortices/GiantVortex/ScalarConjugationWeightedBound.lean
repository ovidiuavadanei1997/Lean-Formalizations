module

public import GiantVortex.ScalarConjugatedKernelRepresentation
public import GiantVortex.ScalarConjugationKernelBounds
public import GiantVortex.GaussianJetIntegralBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Same-weight bounds and inverse-radius comparison for the literal scalar
conjugation. Its differentiated kernel includes the separate multiplier derivative. -/

public section
open Set MeasureTheory
namespace GiantVortex.IntervalC1

theorem exists_conjugation_weighted_bounds {K T R : ℝ} (hKT : K < T)
    (hK : 1 ≤ K) (hhalf : 2*T ≤ R)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T) (G H : Icc K T → ℝ → ℝ)
    (hrep : ∀ F : C(Icc K T, ℝ), ∀ x : Icc K T,
      IntervalIntegrable (fun s => G x s * IccExtend hKT.le F s) volume K T ∧
      IntervalIntegrable (fun s => H x s * IccExtend hKT.le F s) volume K T ∧
      value (S F) x = ∫ s in K..T, G x s * IccExtend hKT.le F s ∧
      velocity (S F) x = ∫ s in K..T, H x s * IccExtend hKT.le F s) :
    ∃ Shat : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      (∀ F : C(Icc K T, ℝ), ∃ Fhalf : C(Icc K T, ℝ),
        (∀ x : Icc K T, Fhalf x = (R-x)^(1/2 : ℝ)*F x) ∧
        (∀ x : Icc K T, value (Shat F) x = (R-x)^(-1/2 : ℝ)*value (S Fhalf) x)) ∧
      ∀ c p C : ℝ, 0 < c → 0 ≤ p → p ≤ c*K^2 → 0 ≤ C →
        (∀ x : Icc K T, ∀ s ∈ Icc K T,
          |G x s| ≤ C/(1+min (x : ℝ) s)*Real.exp (-(4*c)*|(x : ℝ)^2-s^2|)) →
        (∀ x : Icc K T, ∀ s ∈ Icc K T,
          |H x s|/(1+(x : ℝ)) ≤ C/(1+min (x : ℝ) s)*Real.exp (-(4*c)*|(x : ℝ)^2-s^2|)) →
        ∀ F : C(Icc K T, ℝ),
          IntervalGaussian.jetNorm (by linarith only [hK]) c p (Shat F) ≤
            (32*C/(c*K))*IntervalGaussian.sourceNorm (by linarith only [hK]) c p F ∧
          IntervalGaussian.jetNorm (by linarith only [hK]) c p (Shat F-S F) ≤
            (8*(C/c+2*C)/(c*K*R))*IntervalGaussian.sourceNorm (by linarith only [hK]) c p F :=
  have hTR : T < R := by linarith only [hK, hKT, hhalf]
  have hR1 : 1 ≤ R := by linarith only [hK, hKT, hhalf]
  have hRp : 0 < R := zero_lt_one.trans_le hR1
  (exists_conjugation_of_kernel hKT hTR S G H hrep).imp (fun Shat hpacket =>
    ⟨hpacket.1, fun c p C hc hp hpcut hC hG hH F =>
      let a := fun x : Icc K T => (Real.sqrt (R-x))⁻¹
      let ap := fun x : Icc K T => a x/(2*(R-x))
      let b := fun s : ℝ => Real.sqrt (R-s)
      let Ghat := fun (x : Icc K T) s => a x*b s*G x s
      let Hhat := fun (x : Icc K T) s => (ap x*b s*G x s+a x*b s*H x s)/(1+(x : ℝ))
      let Gdiff := fun (x : Icc K T) s => Ghat x s-G x s
      let Hdiff := fun (x : Icc K T) s => Hhat x s-H x s/(1+(x : ℝ))
      let D := (C/c+2*C)/R
      have hD : 0 ≤ D := by dsimp only [D]; positivity
      have henv : ∀ x : Icc K T, ∀ s ∈ Icc K T,
          |Ghat x s| ≤ (4*C)/(1+min (x : ℝ) s)*Real.exp (-2*c*|(x : ℝ)^2-s^2|) ∧
          |Hhat x s| ≤ (4*C)/(1+min (x : ℝ) s)*Real.exp (-2*c*|(x : ℝ)^2-s^2|) ∧
          |Gdiff x s| ≤ D/(1+min (x : ℝ) s)*Real.exp (-2*c*|(x : ℝ)^2-s^2|) ∧
          |Hdiff x s| ≤ D/(1+min (x : ℝ) s)*Real.exp (-2*c*|(x : ℝ)^2-s^2|) :=
        fun x s hs =>
          have hx1 : 1 ≤ (x : ℝ) := hK.trans x.property.1
          have hs1 : 1 ≤ s := hK.trans hs.1
          have hxR : 2*(x : ℝ) ≤ R := (mul_le_mul_of_nonneg_left x.property.2 (by norm_num)).trans hhalf
          have hsR : 2*s ≤ R := (mul_le_mul_of_nonneg_left hs.2 (by norm_num)).trans hhalf
          have hw : 0 < 1+(x : ℝ) := by linarith only [hx1]
          have hqeq : a x*b s = Real.sqrt (R-s)/Real.sqrt (R-x) := by dsimp only [a,b]; ring
          have hqb := RadiusSquareRootMultiplier.sqrt_ratio_bounds hRp
            (zero_le_one.trans hx1) (zero_le_one.trans hs1) hxR hsR
          have hq : |a x*b s| ≤ 2 := (congrArg abs hqeq).trans_le ((abs_of_nonneg hqb.1).trans_le hqb.2.1)
          have hqe : |a x*b s-1| ≤ 2*|(x : ℝ)-s|/R :=
            (congrArg (fun z => |z-1|) hqeq).trans_le hqb.2.2
          have hqd : |ap x*b s/(1+(x : ℝ))| ≤ 2/R :=
            (show |ap x*b s/(1+(x : ℝ))| = |ap x*b s|/(1+(x : ℝ)) from by rw [abs_div,abs_of_pos hw]).trans_le
              ((div_le_div_of_nonneg_right (RadiusSquareRootMultiplier.derivative_factor_bound hRp
                (zero_le_one.trans hx1) (zero_le_one.trans hs1) hxR hsR) hw.le).trans
                (div_le_self (by positivity : 0 ≤ 2/R) (by linarith only [hx1])))
          have hj : |H x s/(1+(x : ℝ))| ≤ C/(1+min (x : ℝ) s)*Real.exp (-(4*c)*|(x : ℝ)^2-s^2|) :=
            (show |H x s/(1+(x : ℝ))| = |H x s|/(1+(x : ℝ)) from by rw [abs_div,abs_of_pos hw]).trans_le (hH x s hs)
          have hn := ScalarConjugationKernelBounds.conjugated_envelopes hc hC hR1 hx1 hs1 hq hqe hqd (hG x s hs) hj
          ⟨hn.1,
            (congrArg abs (show Hhat x s = (ap x*b s/(1+(x : ℝ)))*G x s+(a x*b s)*(H x s/(1+(x : ℝ))) from by dsimp only [Hhat]; ring)).trans_le hn.2.1,
            (congrArg abs (show Gdiff x s = (a x*b s-1)*G x s from by dsimp only [Gdiff,Ghat]; ring)).trans_le hn.2.2.1,
            (congrArg abs (show Hdiff x s = (ap x*b s/(1+(x : ℝ)))*G x s+(a x*b s-1)*(H x s/(1+(x : ℝ))) from by dsimp only [Hdiff,Hhat]; ring)).trans_le hn.2.2.2⟩
      have hdata := hpacket.2 F
      have hb := IntervalGaussian.jetNorm_le_of_integral_envelopes hKT hK hc hp hpcut
        (by positivity : 0 ≤ 4*C) F (Shat F) Ghat Hhat
        (fun x => (hdata x).1) (fun x => (hdata x).2.1)
        (fun x s hs => (henv x s hs).1) (fun x s hs => (henv x s hs).2.1)
        (fun x => (hdata x).2.2.1) (fun x => (hdata x).2.2.2.1)
      have he := IntervalGaussian.jetNorm_le_of_integral_envelopes hKT hK hc hp hpcut hD
        F (Shat F-S F) Gdiff Hdiff
        (fun x => (hdata x).2.2.2.2.1) (fun x => (hdata x).2.2.2.2.2.1)
        (fun x s hs => (henv x s hs).2.2.1) (fun x s hs => (henv x s hs).2.2.2)
        (fun x => (hdata x).2.2.2.2.2.2.1) (fun x => (hdata x).2.2.2.2.2.2.2)
      ⟨hb.trans_eq (by ring), he.trans_eq (by dsimp only [D]; simp only [div_eq_mul_inv,mul_inv]; ring)⟩⟩)

end GiantVortex.IntervalC1
end
