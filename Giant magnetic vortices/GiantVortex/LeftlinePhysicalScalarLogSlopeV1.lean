module

public import GiantVortex.LeftlineUniformScalarLogSlopeV1
public import GiantVortex.LeftlineClosedRayScalarJetScalingV1
public import GiantVortex.LeftlineInterfaceScalarScalingAlgebraV1
public import GiantVortex.LeftlineInterfaceScalarDefectBoundsV1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform physical log slope for ANY actual normalized source scalar state.
Inverse scaling is applied to the already chosen state; no physical mode is
selected or replaced. Common constants precede beta,j and all later points. -/

public section

open Set Real Filter
open scoped Topology

namespace GiantVortex.LeftlinePhysicalScalarLogSlopeV1

open WeberActualModelKernel PrivateWeberModelKernel
open LeftlineClosedRayScalarJetScalingV1 LeftlineInterfaceScalarScalingAlgebraV1
open LeftlineUniformScalarLogSlopeV1

/-- Compact source parameters and the common physical ray produce one
cutoff and one cubic constant for every actual source j-state. The natural
state hypotheses are precisely outputs of the physical source family; the
chosen D/E are retained, so this applies to the same D1/D3 used by Phi. -/
theorem exists_uniform_actual_physical_log_slope
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) (R : ℝ) (hR : 1 ≤ R) :
    ∃ Y0 C : ℝ, R ≤ Y0 ∧ 1 ≤ Y0 ∧ 0 < C ∧
      ∀ (β : J) (j : Icc (1 : ℝ) 3) (D E : C(Iic (-R), ℝ)),
      (∀ y : Iic (-R),
        HasDerivWithinAt (clamp D) (E y) (Iic (-R)) y.val ∧
        HasDerivWithinAt (clamp E)
          (((interfaceOrbit β.val).2 y.val ^ 2 + (β.val : ℝ) *
            (j.val * (interfaceOrbit β.val).1 y.val ^ 2 - 1)) * D y) (Iic (-R)) y.val) →
      Tendsto (fun y : Iic (-R) => D y /
        (Real.rpow |y.val| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β.val : ℝ) * y.val ^ 2 / 2)))
        (comap (fun y : Iic (-R) => y.val) atBot) (𝓝 (1 : ℝ)) →
      (∀ y : Iic (-R), 0 < D y ∧
        (10 / 21 : ℝ) * (Real.rpow |y.val| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β.val : ℝ) * y.val ^ 2 / 2)) ≤ D y ∧
        D y ≤ (12 / 7 : ℝ) * (Real.rpow |y.val| ((Real.sqrt (β.val : ℝ) - 1) / 2) *
          Real.exp (-Real.sqrt (β.val : ℝ) * y.val ^ 2 / 2))) →
      ∀ y : Iic (-R), y.val ≤ -Y0 →
        |E y / D y - (Real.sqrt (β.val : ℝ) * |y.val| -
          ((Real.sqrt (β.val : ℝ) - 1) / 2) / |y.val|)| ≤ C / |y.val| ^ 3 := by
  obtain ⟨c, hc, Q, hQ, hGauss⟩ :=
    LeftlineInterfaceScalarDefect.exists_uniform_rescaled_scalar_defect_gaussian_bound J hJ
  obtain ⟨CW, hCW, hLog⟩ := exists_uniform_normalized_perturbed_log_bound hc hQ.le
  obtain ⟨b, _a, hb, _ha, _hba, hLower⟩ := InterfaceParameterWindow.exists_common_bounds J hJ
  let klo : ℝ := Real.sqrt (min b 1)
  have hklo : 0 < klo := Real.sqrt_pos.mpr (lt_min hb (by norm_num))
  let lo : ℝ := Real.sqrt (2 * klo)
  have hlo : 0 < lo := Real.sqrt_pos.mpr (mul_pos (by norm_num) hklo)
  let X : ℝ := max 4 (2 * R)
  let Y0 : ℝ := max R (X / lo)
  let C : ℝ := CW / (2 * klo)
  have hRY : R ≤ Y0 := le_max_left _ _
  have hYone : 1 ≤ Y0 := hR.trans hRY
  have hXfour : 4 ≤ X := le_max_left _ _
  have hXpos : 0 < X := by linarith only [hXfour]
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hXY : X ≤ lo * Y0 := by
    have h := (div_le_iff₀ hlo).mp (le_max_right R (X / lo))
    simpa only [mul_comm] using h
  refine ⟨Y0, C, hRY, hYone, div_pos hCW (mul_pos (by norm_num) hklo), ?_⟩
  intro β j D E hDE hnormal hCone
  let k : ℝ := Real.sqrt (β.val : ℝ)
  let lam : ℝ := Real.sqrt (2 * k)
  let a : ℝ := (k - 1) / 2
  let amp : ℝ := Real.rpow lam (-a)
  let s : ℝ := lam⁻¹
  let M : ℝ → ℝ := fun y => Real.rpow |y| a * Real.exp (-k * y ^ 2 / 2)
  let p : ℝ → ℝ := fun y => (interfaceOrbit β.val).2 y ^ 2 +
    (β.val : ℝ) * (j.val * (interfaceOrbit β.val).1 y ^ 2 - 1)
  let qreal : ℝ → ℝ := fun x => (2 * k)⁻¹ *
    ((interfaceOrbit β.val).2 (x / lam) ^ 2 - (β.val : ℝ) * (x / lam) ^ 2 +
      j.val * (β.val : ℝ) * (interfaceOrbit β.val).1 (x / lam) ^ 2)
  have hk : 0 < k := Real.sqrt_pos.mpr β.val.property.1
  have hktwo : k ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [β.val.property.2]⟩
  have hklow : klo ≤ k := Real.sqrt_le_sqrt
    ((min_le_left b 1).trans (hLower β.val (subset_closure β.property)))
  have hlam : 0 < lam := Real.sqrt_pos.mpr (mul_pos (by norm_num) hk)
  have hlamtwo : lam ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [hktwo]⟩
  have hlamlow : lo ≤ lam := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hklow (by norm_num))
  have hamp : 0 < amp := Real.rpow_pos_of_pos hlam _
  have hs : 0 < s := inv_pos.mpr hlam
  have hmap : s * (-X) ≤ -R := by
    have hRX : lam * R ≤ X :=
      (mul_le_mul_of_nonneg_right hlamtwo hRpos.le).trans (le_max_right 4 (2 * R))
    have hh : R ≤ X / lam := (le_div_iff₀ hlam).2 (by simpa only [mul_comm] using hRX)
    rw [div_eq_mul_inv] at hh
    dsimp only [s]
    nlinarith only [hh]
  obtain ⟨U, V, hform, hjet⟩ := exists_scaled_scalar_jet (amp := amp⁻¹) hs hmap D E p
    (fun y => (hDE y).1) (fun y => (hDE y).2)
  let point : Iic (-X) → Iic (-R) := fun x =>
    ⟨s * x.val, (mul_le_mul_of_nonneg_left x.property hs.le).trans hmap⟩
  have hcancel (x : ℝ) : lam * (s * x) = x := by
    dsimp only [s]
    field_simp [hlam.ne']
  have hMform (x : Iic (-X)) : M (s * x.val) = amp * weight k x.val := by
    have hxle : x.val ≤ -X := x.property
    have hxneg : x.val < 0 := by linarith only [hxle, hXpos]
    have hh := scaled_model_weight β.val (s * x.val)
    change amp * (Real.rpow |lam * (s * x.val)| a *
      Real.exp (-((lam * (s * x.val)) ^ 2) / 4)) = M (s * x.val) at hh
    rw [hcancel] at hh
    rw [PrivateWeberStateBounds.weight_eq_goal_normalizer k hxneg]
    exact hh.symm
  have hpot (x : ℝ) : s ^ 2 * p (s * x) = x ^ 2 / 4 - k / 2 + qreal x := by
    have hh := scaled_scalar_potential β.val j.val (s * x)
    change lam ^ 2 * ((lam * (s * x)) ^ 2 / 4 - k / 2 +
      (2 * k)⁻¹ * ((interfaceOrbit β.val).2 ((lam * (s * x)) / lam) ^ 2 -
        (β.val : ℝ) * ((lam * (s * x)) / lam) ^ 2 +
        j.val * (β.val : ℝ) * (interfaceOrbit β.val).1 ((lam * (s * x)) / lam) ^ 2)) =
      p (s * x) at hh
    rw [hcancel] at hh
    change lam ^ 2 * (x ^ 2 / 4 - k / 2 + qreal x) = p (s * x) at hh
    rw [← hh]
    dsimp only [s]
    field_simp [hlam.ne']
  have hBackground : InterfaceSolution β.val (interfaceOrbit β.val) :=
    ((interfaceOrbit_characterization β.val).1 _).mpr rfl
  have hqc : Continuous qreal := by
    have hφ := hBackground.1.continuous
    have hΓ := hBackground.2.1.continuous
    dsimp only [qreal]
    fun_prop
  let q : C(Iic (-X), ℝ) := ⟨fun x => qreal x.val, hqc.comp continuous_subtype_val⟩
  have hUV : ∀ x : Iic (-X),
      HasDerivWithinAt (clamp U) (V x) (Iic (-X)) x.val ∧
      HasDerivWithinAt (clamp V) ((x.val ^ 2 / 4 - k / 2 + q x) * U x) (Iic (-X)) x.val := by
    intro x
    refine ⟨(hjet x).1, ?_⟩
    apply (hjet x).2.congr_deriv
    change (s ^ 2 * p (s * x.val)) * U x =
      (x.val ^ 2 / 4 - k / 2 + qreal x.val) * U x
    rw [hpot]
  have hpoint : Tendsto point (comap (fun x : Iic (-X) => x.val) atBot)
      (comap (fun y : Iic (-R) => y.val) atBot) := by
    apply tendsto_comap_iff.mpr
    exact (tendsto_const_mul_atBot_of_pos hs).mpr tendsto_comap
  have hUnorm : Tendsto (fun x : Iic (-X) => U x / weight k x.val)
      (comap (fun x : Iic (-X) => x.val) atBot) (𝓝 (1 : ℝ)) := by
    apply (hnormal.comp hpoint).congr
    intro x
    have hxle : x.val ≤ -X := x.property
    have hxneg : x.val < 0 := by linarith only [hxle, hXpos]
    change D (point x) / M (s * x.val) = U x / weight k x.val
    rw [(hform x).1, hMform x]
    change D (point x) / (amp * weight k x.val) =
      (amp⁻¹ * D (point x)) / weight k x.val
    field_simp [hamp.ne', (weight_pos k hxneg).ne']
  have hUcone : ∀ x : Iic (-X), 0 < U x ∧
      (10 / 21 : ℝ) * weight k x.val ≤ U x ∧ U x ≤ (12 / 7 : ℝ) * weight k x.val := by
    intro x
    have hd := hCone (point x)
    change 0 < D (point x) ∧ (10 / 21 : ℝ) * M (s * x.val) ≤ D (point x) ∧
      D (point x) ≤ (12 / 7 : ℝ) * M (s * x.val) at hd
    rw [hMform x] at hd
    refine ⟨?_, ?_, ?_⟩
    · rw [(hform x).1]
      exact mul_pos (inv_pos.mpr hamp) hd.1
    · calc
        (10 / 21 : ℝ) * weight k x.val = amp⁻¹ * ((10 / 21 : ℝ) * (amp * weight k x.val)) := by
          field_simp [hamp.ne']
        _ ≤ amp⁻¹ * D (point x) := mul_le_mul_of_nonneg_left hd.2.1 (inv_nonneg.mpr hamp.le)
        _ = U x := (hform x).1.symm
    · calc
        U x = amp⁻¹ * D (point x) := (hform x).1
        _ ≤ amp⁻¹ * ((12 / 7 : ℝ) * (amp * weight k x.val)) :=
          mul_le_mul_of_nonneg_left hd.2.2 (inv_nonneg.mpr hamp.le)
        _ = (12 / 7 : ℝ) * weight k x.val := by field_simp [hamp.ne']
  have hq : ∀ x : Iic (-X), |q x| ≤ Q * Real.exp (-c * x.val ^ 2) := by
    intro x
    apply hGauss β.val β.property j.val ?_ x.val ?_
    · rw [abs_of_nonneg (by have hh := j.property.1; linarith only [hh] : 0 ≤ j.val)]
      exact j.property.2
    · have hxle : x.val ≤ -X := x.property
      linarith only [hxle, hXfour]
  intro y hy
  have hyneg : y.val < 0 := by
    have hyle : y.val ≤ -R := y.property
    linarith only [hyle, hRpos]
  have hx : lam * y.val ≤ -X := by
    have hscut : X ≤ lam * Y0 := hXY.trans
      (mul_le_mul_of_nonneg_right hlamlow (zero_le_one.trans hYone))
    have hh := mul_le_mul_of_nonneg_left hy hlam.le
    nlinarith only [hh, hscut]
  let x : Iic (-X) := ⟨lam * y.val, hx⟩
  have hpointEq : point x = y := by
    apply Subtype.ext
    change s * (lam * y.val) = y.val
    dsimp only [s]
    field_simp [hlam.ne']
  have hUx : U x = amp⁻¹ * D y := by
    have hh := (hform x).1
    change U x = amp⁻¹ * D (point x) at hh
    rwa [hpointEq] at hh
  have hVx : V x = amp⁻¹ * s * E y := by
    have hh := (hform x).2
    change V x = amp⁻¹ * s * E (point x) at hh
    rwa [hpointEq] at hh
  have hDf : amp * U x = D y := by rw [hUx]; field_simp [hamp.ne']
  have hEf : amp * lam * V x = E y := by
    rw [hVx]
    dsimp only [s]
    field_simp [hamp.ne', hlam.ne']
  have hw := hLog k hk hktwo X hXfour U V q hUV hUnorm hUcone hq x
  have hp := physical_log_slope_bound_of_scaled_values hklo hklow hamp hyneg (hUcone x).1 hCW.le hw
  change |(amp * lam * V x) / (amp * U x) -
    (k * |y.val| - ((k - 1) / 2) / |y.val|)| ≤ C / |y.val| ^ 3 at hp
  rw [hEf, hDf] at hp
  exact hp

end GiantVortex.LeftlinePhysicalScalarLogSlopeV1

end
