module

public import GiantVortex.LeftlineSourceOperatorFixedPointV1
public import GiantVortex.LeftlineCoupledModeFamilyV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual source mode family with all four joint coordinates, physical
normalization and common Gaussian/cubic endpoint errors. The only source
inputs are the literal compact parameter set and its compactness. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.SourceCoupledModeFamily

open WeberActualModelKernel PrivateGaussianMoments
open LeftlineDampedScalarRowV1 DampedMagneticGreen

theorem exists_actual_source_coupled_mode_family
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) :
    ∃ Y klo Lh Uh Cr Lp Up Lp1 Up1 δ Q CK CL : ℝ,
      1 ≤ Y ∧ 0 < klo ∧ 0 < Lh ∧ 0 < Uh ∧ 0 < Cr ∧
      0 < Lp ∧ 0 < Up ∧ 0 < Lp1 ∧ 0 < Up1 ∧
      δ = klo / 4 ∧ 0 < δ ∧ 0 < Q ∧ 0 < CK ∧ 0 < CL ∧
      (max |4 * ((klo - 1) / 2)| |4 * (1 / 2 : ℝ)| + 2) / (2 * klo) ≤ Y ^ 2 ∧
      (max |2 * ((klo - 1) / 2) - 1| |2 * (1 / 2 : ℝ) - 1| + 2) / klo ≤ Y ^ 2 ∧
      CK * Q * zeroth 0 δ Y ≤ (1 / 4 : ℝ) ∧
      (Uh / Lp) * zeroth 3 δ Y ≤ (1 / 4 : ℝ) ∧
      (Cr * Up) * exp (-δ * Y ^ 2) ≤ (1 / 4 : ℝ) ∧
      ∃ D E V c dc r h0 p p1 q σ : J → C(Iic (-Y), ℝ),
        Continuous (fun z : J × Iic (-Y) => D z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => E z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => V z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => c z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => dc z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => r z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => h0 z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => p z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => p1 z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => q z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => σ z.1 z.2) ∧
        (∀ β : J,
          (klo ≤ Real.sqrt (β.val : ℝ) ∧ Real.sqrt (β.val : ℝ) ≤ 2) ∧
          IntegrableOn (clamp (h0 β)) (Iic (-Y)) ∧
          IntegrableOn (fun t : ℝ => t * clamp (h0 β) t) (Iic (-Y)) ∧
          Tendsto (fun y : Iic (-Y) => D β y /
            (Real.rpow |y.val| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
              Real.exp (-Real.sqrt (β.val : ℝ) * y.val ^ 2 / 2)))
            (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) ∧
          (∀ t x : ℝ, IntegrableOn (fun s : ℝ => (clamp (D β) s ^ 2)⁻¹) (Icc t x)) ∧
          (∀ x t : ℝ, x ≤ -Y → t ≤ -Y →
            0 ≤ kernel (D β) x t ∧ kernel (D β) x t ≤ CK / |t| ∧ CK / |t| ≤ CK) ∧
          ∀ y : Iic (-Y),
            (HasDerivWithinAt (clamp (D β)) (E β y) (Iic (-Y)) y.val ∧
              HasDerivWithinAt (clamp (E β)) (V β y * D β y) (Iic (-Y)) y.val) ∧
            (HasDerivWithinAt (clamp (p β)) (p1 β y) (Iic (-Y)) y.val ∧
              HasDerivWithinAt (clamp (p1 β)) (h0 β y) (Iic (-Y)) y.val) ∧
            (V β y = (interfaceOrbit β.val).2 y.val ^ 2 + (β.val : ℝ) *
                (3 * (interfaceOrbit β.val).1 y.val ^ 2 - 1) ∧
              c β y = 2 * (interfaceOrbit β.val).2 y.val * (interfaceOrbit β.val).1 y.val ∧
              dc β y = 4 * (interfaceOrbit β.val).2 y.val * (interfaceOrbit β.val).1 y.val ∧
              r β y = 2 * (interfaceOrbit β.val).1 y.val ^ 2 ∧
              h0 β y = dc β y * D β y ∧
              q β y * D β y = c β y * p β y ∧
              σ β y * h0 β y = r β y * p β y) ∧
            (0 < D β y ∧ 0 < h0 β y ∧ 0 < p β y ∧ 0 < p1 β y ∧
              0 < c β y ∧ 0 < dc β y ∧ 0 < q β y ∧ 0 ≤ r β y ∧ 0 ≤ σ β y) ∧
            ((10 / 21 : ℝ) * density ((Real.sqrt (β.val : ℝ) - 1) / 2)
                (Real.sqrt (β.val : ℝ) / 2) (-y.val) ≤ D β y ∧
              D β y ≤ (12 / 7 : ℝ) * density ((Real.sqrt (β.val : ℝ) - 1) / 2)
                (Real.sqrt (β.val : ℝ) / 2) (-y.val)) ∧
            (Lh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-y.val) ≤ h0 β y ∧
              h0 β y ≤ Uh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-y.val) ∧
              r β y ≤ (Cr / |y.val|) * h0 β y) ∧
            (p β y = (∫ t : ℝ in Iic y.val, (y.val - t) * clamp (h0 β) t) ∧
              p1 β y = (∫ t : ℝ in Iic y.val, clamp (h0 β) t)) ∧
            (Lp * density (Real.sqrt (β.val : ℝ) - 2) (Real.sqrt (β.val : ℝ)) (-y.val) ≤ p β y ∧
              p β y ≤ Up * density (Real.sqrt (β.val : ℝ) - 2) (Real.sqrt (β.val : ℝ)) (-y.val)) ∧
            (Lp1 * density (Real.sqrt (β.val : ℝ) - 1) (Real.sqrt (β.val : ℝ)) (-y.val) ≤ p1 β y ∧
              p1 β y ≤ Up1 * density (Real.sqrt (β.val : ℝ) - 1) (Real.sqrt (β.val : ℝ)) (-y.val)) ∧
            |D β y * c β y * p β y| ≤ (Uh * Up / 2) *
              density (4 * ((Real.sqrt (β.val : ℝ) - 1) / 2)) (2 * Real.sqrt (β.val : ℝ)) (-y.val) ∧
            |q β y| ≤ Q * exp (-(2 * δ) * y.val ^ 2) ∧
            |σ β y * exp (δ * y.val ^ 2)| ≤ (Cr * Up) * exp (-δ * y.val ^ 2) ∧
            |E β y / D β y - (Real.sqrt (β.val : ℝ) * |y.val| -
              ((Real.sqrt (β.val : ℝ) - 1) / 2) / |y.val|)| ≤ CL / |y.val| ^ 3) ∧
        ∃ (hY : 1 ≤ Y) (hppos : ∀ (β : J) (y : Iic (-Y)), 0 < p β y),
          ∃ S H M : J → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ),
      Continuous S ∧ Continuous H ∧ Continuous M ∧
      (∀ a, ‖S a‖ ≤ (1 / 4 : ℝ) ∧ ‖H a‖ ≤ (1 / 4 : ℝ) ∧ ‖M a‖ ≤ (1 / 4 : ℝ)) ∧
      (∀ a (F : Ici Y →ᵇ ℝ) (r : Ici Y),
        S a F r = (∫ t : ℝ in Ici 0, dampedScalarRow (D a) (q a) δ r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
        H a F r = (∫ t : ℝ in Ici 0, dampedMagneticRow hY (h0 a) (p a) (hppos a) δ r (projIci 0 t) *
          F (projIci Y (Y + t))) ∧
        M a F r = (clamp (σ a) (-(r : ℝ)) * exp (δ * (r : ℝ) ^ 2)) * F r) ∧
      (∀ a (F : Ici Y →ᵇ ℝ),
        Tendsto (fun r : ℝ => H a F (projIci Y r)) atTop (𝓝 (0 : ℝ))) ∧
      ∃ u : J → (Ici Y →ᵇ ℝ), Continuous u ∧
        (∀ a, u a = 1 + H a ((S a + M a) (u a))) ∧
        (∀ a, ‖u a‖ ≤ (4 / 3 : ℝ) ∧ ‖u a - 1‖ ≤ (1 / 3 : ℝ) ∧
          ∀ y : Ici Y, (2 / 3 : ℝ) ≤ u a y ∧ u a y ≤ (4 / 3 : ℝ)) ∧
        (∀ a, Tendsto (fun r : ℝ => u a (projIci Y r)) atTop (𝓝 (1 : ℝ))) ∧
        (∀ a (b : ℝ) (F : Ici Y →ᵇ ℝ),
          F = b • (1 : Ici Y →ᵇ ℝ) + H a ((S a + M a) F) → F = b • u a) ∧
      (∀ v : J → Ici Y →ᵇ ℝ, (∀ β, v β = 1 + H β ((S β + M β) (v β))) → v = u) ∧
      ∃ ce Ce : ℝ, ce = klo / 4 ∧ 0 < ce ∧ 0 < Ce ∧
      ∃ ξ ξp ψ ψp : J → C(Iic (-Y), ℝ),
        Continuous (fun z : J × Iic (-Y) => ξ z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => ξp z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => ψ z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => ψp z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) =>
          (![1, ψ z.1 z.2 / ξ z.1 z.2, ξp z.1 z.2 / ξ z.1 z.2,
            ψp z.1 z.2 / ξ z.1 z.2] : Fin 4 → ℝ)) ∧
        ∀ b,
          (∀ y, HasDerivWithinAt (clamp (ξ b)) (ξp b y) (Iic (-Y)) y.val ∧
            HasDerivWithinAt (clamp (ψ b)) (ψp b y) (Iic (-Y)) y.val ∧
            HasDerivWithinAt (clamp (ξp b)) (V b y * ξ b y + c b y * ψ b y) (Iic (-Y)) y.val ∧
            HasDerivWithinAt (clamp (ψp b)) (dc b y * ξ b y + r b y * ψ b y) (Iic (-Y)) y.val) ∧
          Tendsto (fun y : Iic (-Y) => ξ b y / D b y)
            (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) ∧
          Tendsto (fun y : Iic (-Y) => ξ b y /
            (rpow |y.val| ((Real.sqrt (b.val : ℝ) - 1) / 2) * exp (-Real.sqrt (b.val : ℝ) * y.val ^ 2 / 2)))
            (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) ∧
          Tendsto (ψ b) (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
          Tendsto (ψp b) (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
          ∀ y : Iic (-Y), D b y ≤ ξ b y ∧ 0 < ξ b y ∧
            ξ b y / D b y = 1 + exp (-δ * y.val ^ 2) * S b (u b) (projIci Y (-y.val)) ∧
            ψ b y = p b y * u b (projIci Y (-y.val)) ∧
            |ψ b y / ξ b y| + |ψp b y / ξ b y| ≤ Ce * exp (-ce * y.val ^ 2) ∧
            |ξp b y / ξ b y - (Real.sqrt (b.val : ℝ) * (-y.val) - ((Real.sqrt (b.val : ℝ) - 1) / 2) / (-y.val))| ≤ Ce / (-y.val) ^ 3 := by
  obtain ⟨Y, klo, Lh, Uh, Cr, Lp, Up, Lp1, Up1, δ, Q, CK, CL,
      hY, hklo, hLh, hUh, hCr, hLp, hUp, hLp1, hUp1, hδeq, hδ, hQ, hCK, hCL,
      hcut1, hcut2, hmassS, hmassH, hmassM, D, E, V, c, dc, r, h0, p, p1, q, σ,
      hDj, hEj, hVj, hcj, hdcj, hrj, hhj, hpj, hp1j, hqj, hσj, hdata,
      hYop, hppos, S, H, M, hS, hH, hM, hnorm, hforms, hHzero, huUnique⟩ :=
    SourceCoupledOperatorFixedPoint.exists_actual_source_coupled_operator_fixedPoint_data J hJ
  obtain ⟨u, ⟨hu, hufp, hubounds, hutail, huamplitude⟩, _hunique⟩ := huUnique
  have hpoint (β : J) (y : Iic (-Y)) := (hdata β).2.2.2.2.2.2 y
  have hpositive (β : J) (y : Iic (-Y)) := (hpoint β y).2.2.2.1
  have hcoeff (β : J) (y : Iic (-Y)) := (hpoint β y).2.2.1
  refine ⟨Y, klo, Lh, Uh, Cr, Lp, Up, Lp1, Up1, δ, Q, CK, CL,
    hY, hklo, hLh, hUh, hCr, hLp, hUp, hLp1, hUp1, hδeq, hδ, hQ, hCK, hCL,
    hcut1, hcut2, hmassS, hmassH, hmassM, D, E, V, c, dc, r, h0, p, p1, q, σ,
    hDj, hEj, hVj, hcj, hdcj, hrj, hhj, hpj, hp1j, hqj, hσj, hdata,
    hYop, hppos, S, H, M, hS, hH, hM, hnorm, hforms, hHzero,
    u, hu, hufp, hubounds, hutail, huamplitude, ?_, ?_⟩
  · intro v hv
    funext β
    have ht := huamplitude β 1 (v β) (by simpa only [one_smul] using hv β)
    simpa only [one_smul] using ht
  · apply exists_actual_coupled_mode_family (Q := Q) hklo hYop (by norm_num : (0 : ℝ) < 10 / 21)
      (div_nonneg (mul_nonneg hUh.le hUp.le) (by norm_num)) hUp.le hUp1.le hCL.le hCK.le hδ
      (fun β : J => Real.sqrt (β.val : ℝ)) (fun β => (hdata β).1)
      D E V c dc r h0 p p1 q σ hDj hpj hVj hcj hdcj hrj hcut1 hcut2
      (fun β y => (hpoint β y).1.1) (fun β y => (hpoint β y).1.2)
      (fun β y => (hpoint β y).2.1.1) (fun β y => (hpoint β y).2.1.2)
      (fun β y => (hpositive β y).1) hppos
      (fun β y => (hpositive β y).2.2.2.2.2.2.1.le)
      (fun β y => (hpositive β y).2.1.le)
      (fun β y => (hcoeff β y).2.2.2.2.2.1)
      (fun β y => (hcoeff β y).2.2.2.2.1.symm)
      (fun β y => (hcoeff β y).2.2.2.2.2.2)
      (fun β => (hdata β).2.1) (fun β => (hdata β).2.2.1)
      (fun β y => (hpoint β y).2.2.2.2.2.2.1.1)
      (fun β y => (hpoint β y).2.2.2.2.2.2.1.2)
      (fun β y => (hpoint β y).2.2.2.2.1.1)
      (fun β y => (hpoint β y).2.2.2.2.2.2.2.2.2.1)
      (fun β y => (hpoint β y).2.2.2.2.2.2.2.1.2)
      (fun β y => (hpoint β y).2.2.2.2.2.2.2.2.1.2)
      ?_ ?_ ?_ (fun β => (hdata β).2.2.2.1)
      S H M hS (fun β F s => (hforms β F s).1)
      (fun β F s => (hforms β F s).2.1) (fun β F s => (hforms β F s).2.2)
      (fun β => (hnorm β).1) (fun β => (hnorm β).2.2)
      u hu (fun β s => (by norm_num : (0 : ℝ) ≤ 2 / 3).trans ((hubounds β).2.2 s).1)
      (fun β => (hubounds β).1) hufp
    · intro β y
      have hy : y.val < 0 := by have ht : y.val ≤ -Y := y.property; linarith only [ht, hY]
      simpa only [abs_of_neg hy] using (hpoint β y).2.2.2.2.2.2.2.2.2.2.2.2
    · intro β x t hx ht
      have hb := (hdata β).2.2.2.2.2.1 x t hx ht
      exact hb.2.1.trans hb.2.2
    · intro β t ht
      rw [clamp_apply (q β) ht]
      exact (hpoint β ⟨t, ht⟩).2.2.2.2.2.2.2.2.2.2.1

end GiantVortex.SourceCoupledModeFamily

end
