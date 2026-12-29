module

public import GiantVortex.LeftlineSourceMagneticComparisonsV1
public import GiantVortex.LeftlineSourceMagneticMomentsV1
public import GiantVortex.LeftlineGreenWeightFamilyV1
public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Source-data assembly of actual magnetic weights. Actual scalar families
and their positive interface-amplitude identity are natural intermediate
inputs. Every cutoff and comparison constant is produced before parameters;
all actual moments precede the literal Green families and comparisons. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.SourceMagneticWeightFamily

open PrivateGaussianMoments WeberActualModelKernel
open LeftlineSourceMagneticComparisonsV1 LeftlineSourceMagneticMomentsV1
open LeftlineGreenWeightFamilyV1

theorem exists_common_source_magnetic_weight_families
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J))
    (R : ℝ) (hR : 1 ≤ R)
    (D1 D3 : J → C(Iic (-R), ℝ))
    (hD1joint : Continuous (fun z : J × Iic (-R) => D1 z.1 z.2))
    (hD3joint : Continuous (fun z : J × Iic (-R) => D3 z.1 z.2))
    (A : J → ℝ) (hAcont : Continuous A)
    (Alo Ahi : ℝ) (hAlo : 0 < Alo) (hAhi : 0 < Ahi)
    (hA : ∀ β, Alo ≤ A β ∧ A β ≤ Ahi)
    (hD1 : ∀ β y, (10 / 21 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val) ≤ D1 β y ∧
      D1 β y ≤ (12 / 7 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val))
    (hD3 : ∀ β y, (10 / 21 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val) ≤ D3 β y ∧
      D3 β y ≤ (12 / 7 : ℝ) *
        density ((Real.sqrt (β.val : ℝ) - 1) / 2) (Real.sqrt (β.val : ℝ) / 2) (-y.val))
    (hΦ : ∀ β y, (interfaceOrbit β.val).1 y.val = A β * D1 β y) :
    ∃ (Y : ℝ) (hRY : R ≤ Y) (klo Lh Uh Cr Lp Up Lp1 Up1 : ℝ),
      1 ≤ Y ∧ 0 < klo ∧ 0 < Lh ∧ 0 < Uh ∧ 0 < Cr ∧
      0 < Lp ∧ 0 < Up ∧ 0 < Lp1 ∧ 0 < Up1 ∧
      ∃ h p p1 : J → C(Iic (-Y), ℝ),
        Continuous (fun z : J × Iic (-Y) => h z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => p z.1 z.2) ∧
        Continuous (fun z : J × Iic (-Y) => p1 z.1 z.2) ∧
        ∀ β : J, (klo ≤ Real.sqrt (β.val : ℝ) ∧ Real.sqrt (β.val : ℝ) ≤ 2) ∧
          IntegrableOn (clamp (h β)) (Iic (-Y)) ∧
          IntegrableOn (fun t : ℝ => t * clamp (h β) t) (Iic (-Y)) ∧
          ∀ y : Iic (-Y),
            h β y = 4 * (interfaceOrbit β.val).2 y.val * (interfaceOrbit β.val).1 y.val *
              D3 β ⟨y.val, y.property.trans (neg_le_neg hRY)⟩ ∧
            (0 < h β y ∧
              Lh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-y.val) ≤ h β y ∧
              h β y ≤ Uh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-y.val) ∧
              0 ≤ 2 * (interfaceOrbit β.val).1 y.val ^ 2 ∧
              2 * (interfaceOrbit β.val).1 y.val ^ 2 ≤ (Cr / |y.val|) * h β y) ∧
            (p β y = (∫ t : ℝ in Iic y.val, (y.val - t) * clamp (h β) t) ∧
              p1 β y = (∫ t : ℝ in Iic y.val, clamp (h β) t)) ∧
            (HasDerivWithinAt (clamp (p β)) (p1 β y) (Iic (-Y)) y.val ∧
              HasDerivWithinAt (clamp (p1 β)) (h β y) (Iic (-Y)) y.val) ∧
            (0 < p β y ∧ 0 < p1 β y) ∧
            (Lp * density (Real.sqrt (β.val : ℝ) - 2) (Real.sqrt (β.val : ℝ)) (-y.val) ≤ p β y ∧
              p β y ≤ Up * density (Real.sqrt (β.val : ℝ) - 2) (Real.sqrt (β.val : ℝ)) (-y.val)) ∧
            (Lp1 * density (Real.sqrt (β.val : ℝ) - 1) (Real.sqrt (β.val : ℝ)) (-y.val) ≤ p1 β y ∧
              p1 β y ≤ Up1 * density (Real.sqrt (β.val : ℝ) - 1) (Real.sqrt (β.val : ℝ)) (-y.val)) := by
  obtain ⟨klo, Lh, Uh, Cr, Z, hklo, hLh, hUh, hCr, hRZ, hZ, hcomp⟩ :=
    exists_uniform_actual_magnetic_comparisons J hJ R hR D1 D3 A Alo Ahi hAlo hAhi hA hD1 hD3 hΦ
  obtain ⟨Y, hZY, hY, hgreen⟩ := exists_uniform_green_gaussian_comparisons klo 2 Z hklo
  have hRY : R ≤ Y := hRZ.trans hZY
  let restrict : Iic (-Y) → Iic (-R) :=
    fun y => ⟨y.val, y.property.trans (neg_le_neg hRY)⟩
  have hrestrict : Continuous restrict := continuous_subtype_val.subtype_mk _
  have hycont : Continuous (fun z : J × Iic (-Y) => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hD1new : Continuous (fun z : J × Iic (-Y) => D1 z.1 (restrict z.2)) :=
    hD1joint.comp (continuous_fst.prodMk (hrestrict.comp continuous_snd))
  have hD3new : Continuous (fun z : J × Iic (-Y) => D3 z.1 (restrict z.2)) :=
    hD3joint.comp (continuous_fst.prodMk (hrestrict.comp continuous_snd))
  have hPhi : Continuous (fun z : J × Iic (-Y) => (interfaceOrbit z.1.val).1 z.2.val) :=
    ((hAcont.comp continuous_fst).mul hD1new).congr (fun z => (hΦ z.1 (restrict z.2)).symm)
  have hGamma : Continuous (fun z : J × Iic (-Y) => (interfaceOrbit z.1.val).2 z.2.val) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.gauge_joint_continuous J hJ).comp
      (continuous_fst.prodMk hycont)
  have hhjoint : Continuous (fun z : J × Iic (-Y) =>
      4 * (interfaceOrbit z.1.val).2 z.2.val * (interfaceOrbit z.1.val).1 z.2.val *
        D3 z.1 (restrict z.2)) :=
    (((continuous_const (y := (4 : ℝ))).mul hGamma).mul hPhi).mul hD3new
  let h : J → C(Iic (-Y), ℝ) := fun β =>
    ⟨fun y => 4 * (interfaceOrbit β.val).2 y.val * (interfaceOrbit β.val).1 y.val *
        D3 β (restrict y), hhjoint.comp (continuous_const.prodMk continuous_id)⟩
  have hdata (β : J) (y : Iic (-Y)) :
      klo ≤ Real.sqrt (β.val : ℝ) ∧ Real.sqrt (β.val : ℝ) ≤ 2 ∧ 0 < h β y ∧
      Lh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-y.val) ≤ h β y ∧
      h β y ≤ Uh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-y.val) ∧
      0 ≤ 2 * (interfaceOrbit β.val).1 y.val ^ 2 ∧
      2 * (interfaceOrbit β.val).1 y.val ^ 2 ≤ (Cr / |y.val|) * h β y := by
    exact hcomp β (restrict y) (y.property.trans (neg_le_neg hZY))
  have hwindow (β : J) : Real.sqrt (β.val : ℝ) ∈ Icc klo 2 := by
    have hd := hdata β ⟨-Y, le_rfl⟩
    exact ⟨hd.1, hd.2.1⟩
  obtain ⟨hw, htw, hwbound⟩ := common_gaussian_envelope_moments hklo hUh.le hY
  let w : ℝ → ℝ := fun t => Uh * density 2 klo (-t)
  have hb (β : J) (t : Iic (-Y)) : |h β t| ≤ w t.val := by
    rw [abs_of_pos (hdata β t).2.2.1]
    exact (hdata β t).2.2.2.2.1 |>.trans
      (hwbound (Real.sqrt (β.val : ℝ)) (hwindow β) t.val t.property)
  obtain ⟨p, p1, hpjoint, hp1joint, hactual⟩ :=
    exists_literal_green_weight_families h hhjoint w hw htw hb
  refine ⟨Y, hRY, klo, Lh, Uh, Cr, Lh / (9 * (2 : ℝ) ^ 2), Uh / klo ^ 2,
    Lh / (3 * 2), Uh / klo, hY, hklo, hLh, hUh, hCr,
    div_pos hLh (by norm_num), div_pos hUh (sq_pos_of_pos hklo),
    div_pos hLh (by norm_num), div_pos hUh hklo,
    h, p, p1, hhjoint, hpjoint, hp1joint, ?_⟩
  intro β
  refine ⟨hwindow β, (hactual β).1, (hactual β).2.1, ?_⟩
  have hrawbound (t : ℝ) (ht : t ∈ Iic (-Y)) :
      Lh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-t) ≤ clamp (h β) t ∧
      clamp (h β) t ≤ Uh * density (Real.sqrt (β.val : ℝ)) (Real.sqrt (β.val : ℝ)) (-t) := by
    rw [clamp_apply (h β) ht]
    exact ⟨(hdata β ⟨t, ht⟩).2.2.2.1, (hdata β ⟨t, ht⟩).2.2.2.2.1⟩
  have hg := hgreen (Real.sqrt (β.val : ℝ)) (hwindow β) Y le_rfl
    Lh Uh hLh hUh.le (clamp (h β)) (clamp_continuous (h β)).continuousOn hrawbound
  intro y
  have hj := (hactual β).2.2 y
  have hgy := hg.2.2 y.val y.property
  refine ⟨rfl, (hdata β y).2.2, ⟨hj.1, hj.2.1⟩, ⟨hj.2.2.1, hj.2.2.2.1⟩, ?_, ?_, ?_⟩
  · rw [hj.1, hj.2.1]
    exact ⟨hgy.2.1, hgy.1⟩
  · rw [hj.1]
    exact ⟨hgy.2.2.2.2.1, hgy.2.2.2.2.2⟩
  · rw [hj.2.1]
    exact ⟨hgy.2.2.1, hgy.2.2.2.1⟩

end GiantVortex.SourceMagneticWeightFamily

end
