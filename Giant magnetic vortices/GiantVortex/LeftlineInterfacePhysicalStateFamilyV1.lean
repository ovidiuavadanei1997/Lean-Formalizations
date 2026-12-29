module

public import GiantVortex.LeftlineInterfaceScaledStateFamilyV1
public import GiantVortex.LeftlineInterfaceScalarScalingAlgebraV1
public import GiantVortex.LeftlineClosedRayScalarJetScalingV1
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual source scalar states in the physical coordinate. The amplitude
and the velocity scale are retained, and one physical ray works for every
parameter and every j in the common source coefficient interval. -/

public section

open Real Set Filter
open scoped Topology

namespace GiantVortex.InterfacePhysicalStateFamily

open WeberActualModelKernel PrivateWeberModelKernel
open LeftlineClosedRayScalarJetScalingV1 LeftlineInterfaceScalarScalingAlgebraV1

/-- A compact source parameter set produces one physical tail carrying both
actual scalar ODE jets, joint position/velocity continuity and coefficient-one
physical Gaussian normalization for all coefficients between one and three. -/
theorem exists_common_interface_physical_state_family
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∃ D E : (J × Icc (1 : ℝ) 3) → C(Iic (-R), ℝ),
        Continuous (fun p : (J × Icc (1 : ℝ) 3) × Iic (-R) => D p.1 p.2) ∧
        Continuous (fun p : (J × Icc (1 : ℝ) 3) × Iic (-R) => E p.1 p.2) ∧
        ∀ a : J × Icc (1 : ℝ) 3,
          (∀ y : Iic (-R),
            HasDerivWithinAt (clamp (D a)) (E a y) (Iic (-R)) (y : ℝ) ∧
            HasDerivWithinAt (clamp (E a))
              (((interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).2 y ^ 2 +
                (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
                  ((a.2 : ℝ) * (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).1 y ^ 2 - 1)) *
                D a y) (Iic (-R)) (y : ℝ)) ∧
          Tendsto (fun y : Iic (-R) => D a y /
            (Real.rpow |(y : ℝ)| ((Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) - 1) / 2) *
              Real.exp (-Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) * (y : ℝ) ^ 2 / 2)))
            (comap (fun y : Iic (-R) => (y : ℝ)) atBot) (𝓝 (1 : ℝ)) ∧
          (∀ y : Iic (-R), 0 < D a y ∧
            (10 / 21 : ℝ) *
              (Real.rpow |(y : ℝ)| ((Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) - 1) / 2) *
                Real.exp (-Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) * (y : ℝ) ^ 2 / 2)) ≤ D a y ∧
            D a y ≤ (12 / 7 : ℝ) *
              (Real.rpow |(y : ℝ)| ((Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) - 1) / 2) *
                Real.exp (-Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) * (y : ℝ) ^ 2 / 2))) := by
  obtain ⟨X, hX, U, V, hUjoint, hVjoint, hstate⟩ :=
    InterfaceScaledStateFamily.exists_common_interface_scaled_state_family J hJ
  obtain ⟨b, _, hb, _, _, hlower⟩ := InterfaceParameterWindow.exists_common_bounds J hJ
  let k : J × Icc (1 : ℝ) 3 → ℝ :=
    fun a => Real.sqrt (((a.1 : Ioo (0 : ℝ) 4) : ℝ))
  let lam : J × Icc (1 : ℝ) 3 → ℝ := fun a => Real.sqrt (2 * k a)
  let amp : J × Icc (1 : ℝ) 3 → ℝ := fun a => Real.rpow (lam a) (-((k a - 1) / 2))
  let lo : ℝ := Real.sqrt (2 * Real.sqrt (min b 1))
  have hbmin : 0 < min b 1 := lt_min hb (by norm_num)
  have hlo : 0 < lo := Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hbmin))
  have hk (a : J × Icc (1 : ℝ) 3) : 0 < k a :=
    Real.sqrt_pos.mpr (a.1 : Ioo (0 : ℝ) 4).property.1
  have hlam (a : J × Icc (1 : ℝ) 3) : 0 < lam a :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) (hk a))
  have hamp (a : J × Icc (1 : ℝ) 3) : 0 < amp a := Real.rpow_pos_of_pos (hlam a) _
  have hlowerlam (a : J × Icc (1 : ℝ) 3) : lo ≤ lam a :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((min_le_left b 1).trans
        (hlower a.1 (subset_closure a.1.property)))) (by norm_num))
  let R : ℝ := max 1 (X / lo)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hXR : X ≤ lo * R := by
    have h := (div_le_iff₀ hlo).mp (le_max_right 1 (X / lo))
    simpa only [mul_comm] using h
  have hmap (a : J × Icc (1 : ℝ) 3) : lam a * (-R) ≤ -X := by
    have h := hXR.trans (mul_le_mul_of_nonneg_right (hlowerlam a) hRpos.le)
    linarith only [h]
  have hkcont : Continuous k := Real.continuous_sqrt.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  have hlamcont : Continuous lam := Real.continuous_sqrt.comp
    ((continuous_const (y := (2 : ℝ))).mul hkcont)
  have hampcont : Continuous amp :=
    hlamcont.rpow (((hkcont.sub continuous_const).div_const 2).neg)
      (fun a => Or.inl (hlam a).ne')
  have hDjoint := scaled_family_joint_continuous U hUjoint lam amp
    hlamcont hampcont hlam hmap
  have hEjoint := scaled_family_joint_continuous V hVjoint lam (fun a => amp a * lam a)
    hlamcont (hampcont.mul hlamcont) hlam hmap
  let point (a : J × Icc (1 : ℝ) 3) (y : Iic (-R)) : Iic (-X) :=
    ⟨lam a * (y : ℝ),
      (mul_le_mul_of_nonneg_left y.property (hlam a).le).trans (hmap a)⟩
  let D : (J × Icc (1 : ℝ) 3) → C(Iic (-R), ℝ) := fun a =>
    ⟨fun y => amp a * U a (point a y),
      hDjoint.comp (continuous_const.prodMk continuous_id)⟩
  let E : (J × Icc (1 : ℝ) 3) → C(Iic (-R), ℝ) := fun a =>
    ⟨fun y => amp a * lam a * V a (point a y),
      hEjoint.comp (continuous_const.prodMk continuous_id)⟩
  let pot : (J × Icc (1 : ℝ) 3) → ℝ → ℝ := fun a x =>
    x ^ 2 / 4 - k a / 2 + (2 * k a)⁻¹ *
      ((interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).2 (x / lam a) ^ 2 -
        (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) * (x / lam a) ^ 2 +
        (a.2 : ℝ) * (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
          (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).1 (x / lam a) ^ 2)
  have hpot (a : J × Icc (1 : ℝ) 3) (y : ℝ) :
      lam a ^ 2 * pot a (lam a * y) =
        (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).2 y ^ 2 +
          (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
            ((a.2 : ℝ) * (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).1 y ^ 2 - 1) :=
    scaled_scalar_potential a.1 a.2 y
  have hjets (a : J × Icc (1 : ℝ) 3) (y : Iic (-R)) :
      HasDerivWithinAt (clamp (D a)) (E a y) (Iic (-R)) (y : ℝ) ∧
      HasDerivWithinAt (clamp (E a))
        (((interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).2 y ^ 2 +
          (((a.1 : Ioo (0 : ℝ) 4) : ℝ)) *
            ((a.2 : ℝ) * (interfaceOrbit (a.1 : Ioo (0 : ℝ) 4)).1 y ^ 2 - 1)) * D a y)
          (Iic (-R)) (y : ℝ) := by
    obtain ⟨Ds, Es, hform, hjet⟩ := exists_scaled_scalar_jet (hlam a) (hmap a)
      (U a) (V a) (pot a) (fun x => ((hstate a).1 x).1)
        (fun x => ((hstate a).1 x).2)
    have hDs : Ds = D a := ContinuousMap.ext (fun z => (hform z).1)
    have hEs : Es = E a := ContinuousMap.ext (fun z => (hform z).2)
    rw [hDs, hEs] at hjet
    simpa only [hpot] using hjet y
  let M : (J × Icc (1 : ℝ) 3) → ℝ → ℝ := fun a y =>
    Real.rpow |y| ((k a - 1) / 2) * Real.exp (-k a * y ^ 2 / 2)
  have hpointneg (a : J × Icc (1 : ℝ) 3) (y : Iic (-R)) : (point a y : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (hlam a)
      (lt_of_le_of_lt y.property (neg_neg_of_pos hRpos))
  have hweight (a : J × Icc (1 : ℝ) 3) (y : Iic (-R)) :
      amp a * weight (k a) (point a y) = M a y := by
    simpa only [amp, k, lam, point, M, weight, abs_of_neg (hpointneg a y), Real.rpow_eq_pow]
      using scaled_model_weight (a.1 : Ioo (0 : ℝ) 4) y
  have hMpos (a : J × Icc (1 : ℝ) 3) (y : Iic (-R)) : 0 < M a y := by
    rw [← hweight a y]
    exact mul_pos (hamp a) (weight_pos (k a) (hpointneg a y))
  have hnormal (a : J × Icc (1 : ℝ) 3) :
      Tendsto (fun y : Iic (-R) => D a y / M a y)
        (comap (fun y : Iic (-R) => (y : ℝ)) atBot) (𝓝 (1 : ℝ)) := by
    have hpoint : Tendsto (point a)
        (comap (fun y : Iic (-R) => (y : ℝ)) atBot)
        (comap (fun x : Iic (-X) => (x : ℝ)) atBot) := by
      apply tendsto_comap_iff.mpr
      exact (tendsto_const_mul_atBot_of_pos (hlam a)).mpr tendsto_comap
    have hn := ((hstate a).2.1).comp hpoint
    apply hn.congr'
    apply Eventually.of_forall
    intro y
    change U a (point a y) / weight (k a) (point a y) =
      (amp a * U a (point a y)) / M a y
    apply (div_eq_div_iff (weight_pos (k a) (hpointneg a y)).ne'
      (hMpos a y).ne').2
    rw [← hweight a y]
    ring
  refine ⟨R, hR, D, E, hDjoint, hEjoint, ?_⟩
  intro a
  refine ⟨hjets a, hnormal a, ?_⟩
  intro y
  have hs := (hstate a).2.2 (point a y)
  refine ⟨mul_pos (hamp a) hs.1, ?_, ?_⟩
  · change (10 / 21 : ℝ) * M a y ≤ amp a * U a (point a y)
    rw [← hweight a y]
    have h := mul_le_mul_of_nonneg_left hs.2.1 (hamp a).le
    simpa only [mul_left_comm] using h
  · change amp a * U a (point a y) ≤ (12 / 7 : ℝ) * M a y
    rw [← hweight a y]
    have h := mul_le_mul_of_nonneg_left hs.2.2 (hamp a).le
    simpa only [mul_left_comm] using h

end GiantVortex.InterfacePhysicalStateFamily

end
