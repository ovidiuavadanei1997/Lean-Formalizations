module

public import GiantVortex.LeftlineActualPhiAmplitudeV1
public import GiantVortex.LeftlineSourceMagneticWeightFamilyV1
public import GiantVortex.LeftlineAbstractCouplingFamiliesV1
public import GiantVortex.LeftlinePhysicalKernelUniformBoundV1
public import GiantVortex.LeftlinePhysicalScalarLogSlopeV1
public import GiantVortex.LeftlineGaussianForcingPreludeV1
public import GiantVortex.LeftlineCommonThreeMassCutoffV1
public import GiantVortex.LeftlineSameTailRestrictionsV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Source tail data from the literal compact parameter-set hypothesis.
The physical family is selected once; every subsequent tail uses restrictions
of that same family. All numerical floors precede the final common carrier. -/

public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace GiantVortex.SourceTailDataAssembly

open WeberActualModelKernel PrivateGaussianMoments

/-- Actual source data and one common smallness ray. The only source inputs
are the parameter set and its compactness; no model, envelope, fixed point,
weighted membership or mode is assumed. -/
theorem exists_actual_source_tail_data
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
        ∀ β : J,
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
              ((Real.sqrt (β.val : ℝ) - 1) / 2) / |y.val|)| ≤ CL / |y.val| ^ 3 := by
  have hJc : IsCompact (closure J) := by simpa only [hJ.isClosed.closure_eq] using hJ
  obtain ⟨R, hR, DS, ES, hDS, hES, hstates, Amp, hAmp, Alo, Ahi, hAlo, hAhi, hAmpdata⟩ :=
    LeftlineActualPhiAmplitudeV1.exists_common_physical_family_with_actual_phi_amplitude J hJc
  let j1 : Icc (1 : ℝ) 3 := ⟨1, by constructor <;> norm_num⟩
  let j3 : Icc (1 : ℝ) 3 := ⟨3, by constructor <;> norm_num⟩
  let D1 : J → C(Iic (-R), ℝ) := fun β => DS (β, j1)
  let D3 : J → C(Iic (-R), ℝ) := fun β => DS (β, j3)
  let E3 : J → C(Iic (-R), ℝ) := fun β => ES (β, j3)
  have hD1 : Continuous (fun z : J × Iic (-R) => D1 z.1 z.2) :=
    hDS.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hD3 : Continuous (fun z : J × Iic (-R) => D3 z.1 z.2) :=
    hDS.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hE3 : Continuous (fun z : J × Iic (-R) => E3 z.1 z.2) :=
    hES.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hden (β : J) (y : Iic (-R)) :
      (Real.rpow |y.val| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
        Real.exp (-Real.sqrt (β.val : ℝ) * y.val ^ 2 / 2)) =
      density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val) := by
    have hy : y.val < 0 := by have ht : y.val ≤ -R := y.property; linarith only [ht, hR]
    simp only [density, abs_of_neg hy, Real.rpow_eq_pow, neg_sq]
    congr 2
    ring
  have hD1bounds (β : J) (y : Iic (-R)) := (hstates (β, j1)).2.2 y
  have hD3bounds (β : J) (y : Iic (-R)) := (hstates (β, j3)).2.2 y
  obtain ⟨W0, hRW, klo, Lh, Uh, Cr, Lp, Up, Lp1, Up1,
      hW, hklo, hLh, hUh, hCr, hLp, hUp, hLp1, hUp1,
      hw, pw, p1w, hhw, hpw, hp1w, hwdata⟩ :=
    SourceMagneticWeightFamily.exists_common_source_magnetic_weight_families J hJc R hR
      D1 D3 hD1 hD3 Amp hAmp Alo Ahi hAlo hAhi
      (fun β => ⟨(hAmpdata β).2.1, (hAmpdata β).2.2.1⟩)
      (fun β y => by simpa only [← hden β y] using (hD1bounds β y).2)
      (fun β y => by simpa only [← hden β y] using (hD3bounds β y).2)
      (fun β y => (hAmpdata β).2.2.2.2 y |>.1)
  let hWR : -W0 ≤ -R := neg_le_neg hRW
  let Dw : J → C(Iic (-W0), ℝ) := fun β => restrictContinuous hWR (D3 β)
  let Ew : J → C(Iic (-W0), ℝ) := fun β => restrictContinuous hWR (E3 β)
  have hDw := restrict_family_joint_continuous hWR D3 hD3
  have hEw := restrict_family_joint_continuous hWR E3 hE3
  have hyw : Continuous (fun z : J × Iic (-W0) => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hPhij : Continuous (fun z : J × Iic (-W0) => (interfaceOrbit z.1.val).1 z.2.val) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJc).comp
      (continuous_fst.prodMk hyw)
  let rw : J → C(Iic (-W0), ℝ) := fun β =>
    ⟨fun y => 2 * (interfaceOrbit β.val).1 y.val ^ 2,
      (continuous_const.mul ((hPhij.comp (continuous_const.prodMk continuous_id)).pow 2))⟩
  have hrw : Continuous (fun z : J × Iic (-W0) => rw z.1 z.2) :=
    continuous_const.mul (hPhij.pow 2)
  have hwb (β : J) (y : Iic (-W0)) := (hwdata β).2.2.2 y
  have hDb (β : J) (y : Iic (-W0)) :
      (10 / 21 : ℝ) * density ((Real.sqrt (β.val : ℝ) - 1) / 2)
          (Real.sqrt (β.val : ℝ) / 2) (-y.val) ≤ Dw β y ∧
        Dw β y ≤ (12 / 7 : ℝ) * density ((Real.sqrt (β.val : ℝ) - 1) / 2)
          (Real.sqrt (β.val : ℝ) / 2) (-y.val) := by
    change (10 / 21 : ℝ) * _ ≤ D3 β ⟨y.val, y.property.trans hWR⟩ ∧
      D3 β ⟨y.val, y.property.trans hWR⟩ ≤ (12 / 7 : ℝ) * _
    simpa only [← hden β ⟨y.val, y.property.trans hWR⟩] using
      (hD3bounds β ⟨y.val, y.property.trans hWR⟩).2
  obtain ⟨cw, dcw, qw, σw, hcw, hdcw, hqw, hσw, hforms, hcvals,
      δ, Q, hδeq, hδ, hQ, hqG, hσG, _hσdamped, _hσtail⟩ :=
    AbstractCouplingCoefficients.exists_literal_coupling_families hW hklo
      (by norm_num : (0 : ℝ) < 10 / 21) hUh.le hUp.le hCr.le
      (fun β : J => Real.sqrt (β.val : ℝ)) (fun β => (hwdata β).1)
      Dw hw pw rw hDw hhw hpw hrw (fun β y => (hwb β y).2.1.1)
      (fun β y => (hwb β y).2.2.2.2.1.1) (fun β y => (hwb β y).2.1.2.2.2.1)
      (fun β y => (hDb β y).1) (fun β y => (hwb β y).2.1.2.2.1)
      (fun β y => (hwb β y).2.2.2.2.2.1.2)
      (fun β y => (hwb β y).2.1.2.2.2.2)
  obtain ⟨YK, CK, hYK, hCK, hKall⟩ :=
    LeftlinePhysicalKernelUniformBoundV1.exists_uniform_physical_kernel_bound hklo
  obtain ⟨YL, CL, hRYL, hYL, hCL, hLogall⟩ :=
    LeftlinePhysicalScalarLogSlopeV1.exists_uniform_actual_physical_log_slope J hJc R hR
  obtain ⟨YF, hYF, hF0, hF1⟩ :=
    LeftlineGaussianForcingPreludeV1.exists_common_gaussian_forcing_cutoff
      ((klo - 1) / 2) (1 / 2) klo hklo
  let floor : ℝ := max W0 (max YK (max YL YF))
  obtain ⟨Y, hfloor, hY, hmassall⟩ :=
    exists_common_three_mass_cutoff hδ (CK * Q) (Uh / Lp) (Cr * Up) floor
  have hWY : W0 ≤ Y := (le_max_left _ _).trans hfloor
  have hKY : YK ≤ Y := (le_max_left YK (max YL YF)).trans
    ((le_max_right W0 (max YK (max YL YF))).trans hfloor)
  have hLY : YL ≤ Y := (le_max_left YL YF).trans
    ((le_max_right YK (max YL YF)).trans
      ((le_max_right W0 (max YK (max YL YF))).trans hfloor))
  have hFY : YF ≤ Y := (le_max_right YL YF).trans
    ((le_max_right YK (max YL YF)).trans
      ((le_max_right W0 (max YK (max YL YF))).trans hfloor))
  have hWnew : -Y ≤ -W0 := neg_le_neg hWY
  have hRnew : -Y ≤ -R := neg_le_neg (hRW.trans hWY)
  let D : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (Dw β)
  let E : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (Ew β)
  let h0 : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (hw β)
  let p : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (pw β)
  let p1 : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (p1w β)
  let c : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (cw β)
  let dc : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (dcw β)
  let r : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (rw β)
  let q : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (qw β)
  let σ : J → C(Iic (-Y), ℝ) := fun β => restrictContinuous hWnew (σw β)
  have hyj : Continuous (fun z : J × Iic (-Y) => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hPj : Continuous (fun z : J × Iic (-Y) => (interfaceOrbit z.1.val).1 z.2.val) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJc).comp
      (continuous_fst.prodMk hyj)
  have hGj : Continuous (fun z : J × Iic (-Y) => (interfaceOrbit z.1.val).2 z.2.val) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.gauge_joint_continuous J hJc).comp
      (continuous_fst.prodMk hyj)
  have hbetaj : Continuous (fun z : J × Iic (-Y) => (z.1.val : ℝ)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hVj : Continuous (fun z : J × Iic (-Y) =>
      (interfaceOrbit z.1.val).2 z.2.val ^ 2 + (z.1.val : ℝ) *
        (3 * (interfaceOrbit z.1.val).1 z.2.val ^ 2 - 1)) :=
    (hGj.pow 2).add (hbetaj.mul ((continuous_const.mul (hPj.pow 2)).sub continuous_const))
  let V : J → C(Iic (-Y), ℝ) := fun β =>
    ⟨fun y => (interfaceOrbit β.val).2 y.val ^ 2 + (β.val : ℝ) *
      (3 * (interfaceOrbit β.val).1 y.val ^ 2 - 1),
      hVj.comp (continuous_const.prodMk continuous_id)⟩
  have hmass := hmassall Y le_rfl
  refine ⟨Y, klo, Lh, Uh, Cr, Lp, Up, Lp1, Up1, δ, Q, CK, CL,
    hY, hklo, hLh, hUh, hCr, hLp, hUp, hLp1, hUp1, hδeq, hδ, hQ, hCK, hCL,
    hF0.trans (pow_le_pow_left₀ (zero_le_one.trans hYF) hFY 2),
    hF1.trans (pow_le_pow_left₀ (zero_le_one.trans hYF) hFY 2),
    hmass.1, hmass.2.1, hmass.2.2, D, E, V, c, dc, r, h0, p, p1, q, σ,
    restrict_family_joint_continuous hWnew Dw hDw,
    restrict_family_joint_continuous hWnew Ew hEw, hVj,
    restrict_family_joint_continuous hWnew cw hcw,
    restrict_family_joint_continuous hWnew dcw hdcw,
    restrict_family_joint_continuous hWnew rw hrw,
    restrict_family_joint_continuous hWnew hw hhw,
    restrict_family_joint_continuous hWnew pw hpw,
    restrict_family_joint_continuous hWnew p1w hp1w,
    restrict_family_joint_continuous hWnew qw hqw,
    restrict_family_joint_continuous hWnew σw hσw, ?_⟩
  intro β
  have hgreen := restrict_actual_green_weights hWnew (hw β) (pw β) (p1w β)
    (hwdata β).2.1 (hwdata β).2.2.1
    (fun y => (hwb β y).2.2.1.1) (fun y => (hwb β y).2.2.1.2)
  have hnorm := restrict_normalization hRnew (D3 β)
    (fun y : ℝ => Real.rpow |y| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
      Real.exp (-Real.sqrt (β.val : ℝ) * y ^ 2 / 2)) (hstates (β, j3)).2.1
  have hscaled (y : Iic (-Y)) :
      Real.rpow (Real.sqrt (2 * Real.sqrt (β.val : ℝ))) (-((Real.sqrt (β.val : ℝ) - 1) / 2)) *
        PrivateWeberModelKernel.weight (Real.sqrt (β.val : ℝ))
          (Real.sqrt (2 * Real.sqrt (β.val : ℝ)) * y.val) =
      density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val) := by
    have hlam : 0 < Real.sqrt (2 * Real.sqrt (β.val : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr β.val.property.1))
    have hy : y.val < 0 := by have ht : y.val ≤ -Y := y.property; linarith only [ht, hY]
    have hmul : Real.sqrt (2 * Real.sqrt (β.val : ℝ)) * y.val < 0 := mul_neg_of_pos_of_neg hlam hy
    simpa only [PrivateWeberModelKernel.weight, abs_of_neg hmul, Real.rpow_eq_pow] using
      (LeftlineInterfaceScalarScalingAlgebraV1.scaled_model_weight β.val y.val).trans
        (hden β ⟨y.val, y.property.trans hRnew⟩)
  have hK := hKall (Real.sqrt (β.val : ℝ)) (hwdata β).1.1 Y hKY
    (Real.rpow (Real.sqrt (2 * Real.sqrt (β.val : ℝ))) (-((Real.sqrt (β.val : ℝ) - 1) / 2)))
    (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr β.val.property.1))) _) (D β)
    (fun y => by
      rw [hscaled y]
      change (10 / 21 : ℝ) * _ ≤ Dw β ⟨y.val, y.property.trans hWnew⟩ ∧
        Dw β ⟨y.val, y.property.trans hWnew⟩ ≤ (12 / 7 : ℝ) * _
      exact hDb β ⟨y.val, y.property.trans hWnew⟩)
  refine ⟨(hwdata β).1, hgreen.1, hgreen.2.1, hnorm, hK.2.1, hK.2.2, ?_⟩
  intro y
  let yw : Iic (-W0) := ⟨y.val, y.property.trans hWnew⟩
  let yr : Iic (-R) := ⟨y.val, y.property.trans hRnew⟩
  have hwy := hwb β yw
  have hcy := hcvals β yw
  have hcf := hforms β yw
  have hDpos : 0 < D β y := (hD3bounds β yr).1
  have hcn (D0 h γ φ c0 d0 : ℝ) (hD0 : D0 ≠ 0)
      (hh : h = 4 * γ * φ * D0) (hc0 : c0 = h / (2 * D0))
      (hd0 : d0 = h / D0) : c0 = 2 * γ * φ ∧ d0 = 4 * γ * φ := by
    constructor
    · rw [hc0, hh]; field_simp [hD0]; ring
    · rw [hd0, hh]; field_simp [hD0]
  have hsource := hcn (D β y) (h0 β y) ((interfaceOrbit β.val).2 y.val)
    ((interfaceOrbit β.val).1 y.val) (c β y) (dc β y) hDpos.ne'
    hwy.1 hcf.1 hcf.2.1
  have hDjet := (hstates (β, j3)).1 yr
  rcases hwy with ⟨hhform, ⟨hhpos, hhlo, hhup, hrnonneg, hrbound⟩,
    hgreens, hPjet, ⟨hppos, hp1pos⟩, hpbounds, hp1bounds⟩
  rcases hcy with ⟨hcpos, hdcpos, hqpos, hσnonneg, hqeq, hdceq, h2ceq, hforce, hsigbound⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨rfl, hsource.1, hsource.2, rfl, hdceq.symm, hqeq, ?_⟩,
    ⟨hDpos, hhpos, hppos, hp1pos, hcpos, hdcpos, hqpos, hrnonneg, hσnonneg⟩,
    hDb β yw, ⟨hhlo, hhup, hrbound⟩,
    hgreen.2.2 y, hpbounds, hp1bounds, hforce, hqG β yw, hσG β yw, ?_⟩
  · exact hasDerivWithinAt_clamp_restrict hRnew (D3 β) y.property hDjet.1
  · exact hasDerivWithinAt_clamp_restrict hRnew (E3 β) y.property hDjet.2
  · exact hasDerivWithinAt_clamp_restrict hWnew (pw β) y.property hPjet.1
  · exact hasDerivWithinAt_clamp_restrict hWnew (p1w β) y.property hPjet.2
  · change σw β yw * hw β yw = rw β yw * pw β yw
    rw [hcf.2.2.2]
    exact div_mul_cancel₀ _ hhpos.ne'
  · exact hLogall β j3 (D3 β) (E3 β) (hstates (β, j3)).1
      (hstates (β, j3)).2.1 (hstates (β, j3)).2.2 yr (y.property.trans (neg_le_neg hLY))

end GiantVortex.SourceTailDataAssembly

end
