module

public import GiantVortex.LeftlineActualPhiAmplitudeV1
public import GiantVortex.LeftlinePhysicalScalarLogSlopeV1
public import GiantVortex.PrivateRawRayQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual continuous physical tail amplitude, ratio bound and inward
logarithmic-derivative error, extracted from the same normalized Weber family. -/

public section
open Set Real Filter
open scoped Topology
namespace GiantVortex.InterfaceWKB

theorem exists_uniform_physical_tail_data (J : Set (Ioo (0 : ℝ) 4))
    (hJ : IsCompact (closure J)) :
    ∃ Ctail : J → ℝ, Continuous Ctail ∧
      (∃ c : ℝ, 0 < c ∧ ∀ β, c ≤ Ctail β) ∧
      ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ β : J, 0 < Ctail β ∧
        Tendsto (fun η : ℝ => (interfaceOrbit β).1 (-η) /
          (Ctail β * (η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2))))
          atTop (𝓝 1) ∧
        ∀ η : ℝ, Y₀ ≤ η →
          (interfaceOrbit β).1 (-η) /
            (Ctail β * (η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2))) ≤ 12 / 7 ∧
          |(-deriv (interfaceOrbit β).1 (-η)) / (interfaceOrbit β).1 (-η) -
            ((sqrt (β : ℝ) - 1) / (2 * η) - sqrt (β : ℝ) * η)| ≤ C / η ^ 3 := by
  obtain ⟨R, hR, D, E, _hD, _hE, hstate, Amp, hAmp, Alo, Ahi, hAlo, _hAhi, hA⟩ :=
    LeftlineActualPhiAmplitudeV1.exists_common_physical_family_with_actual_phi_amplitude J hJ
  obtain ⟨Y₀, C, hRY, hY, hC, hlog⟩ :=
    LeftlinePhysicalScalarLogSlopeV1.exists_uniform_actual_physical_log_slope J hJ R hR
  let jone : Icc (1 : ℝ) 3 := ⟨1, by constructor <;> norm_num⟩
  refine ⟨Amp, hAmp, ⟨Alo, hAlo, fun β => (hA β).2.1⟩, Y₀, hY, C, hC, fun β => ?_⟩
  let M := fun η : ℝ => η ^ ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * η ^ 2 / 2)
  have hmpos (η : ℝ) (hη : R ≤ η) : 0 < M η :=
    mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le (hR.trans hη)) _) (exp_pos _)
  have hM (η : ℝ) (hη : R ≤ η) :
      Real.rpow |(-η)| ((sqrt (β : ℝ) - 1) / 2) * exp (-sqrt (β : ℝ) * (-η) ^ 2 / 2) = M η := by
    simp only [M, abs_neg, abs_of_nonneg (zero_le_one.trans (hR.trans hη)), neg_sq, Real.rpow_eq_pow]
  have hratio (η : ℝ) (hη : R ≤ η) :
      (interfaceOrbit β).1 (-η) / (Amp β * M η) =
        D (β, jone) ⟨-η, neg_le_neg hη⟩ / M η := by
    rw [((hA β).2.2.2.2 ⟨-η, neg_le_neg hη⟩).1]
    exact mul_div_mul_left _ _ (hA β).1.ne'
  have ht : Tendsto (fun η => (interfaceOrbit β).1 (-η) / (Amp β * M η)) atTop (𝓝 1) := by
    have hn := ((hstate (β, jone)).2.1.comp (PrivateRawRayQuotient.clamp_tendsto_atBot (-R))).comp
      tendsto_neg_atTop_atBot
    apply hn.congr'
    filter_upwards [eventually_ge_atTop R] with η hη
    simpa only [Function.comp_def, min_eq_left (neg_le_neg hη), hM η hη] using (hratio η hη).symm
  refine ⟨(hA β).1, ht, fun η hη => ?_⟩
  have hηR : R ≤ η := hRY.trans hη
  have hb := ((hstate (β, jone)).2.2 ⟨-η, neg_le_neg hηR⟩).2.2
  have hs := hlog β jone (D (β, jone)) (E (β, jone))
    (hstate (β, jone)).1 (hstate (β, jone)).2.1 (hstate (β, jone)).2.2
    ⟨-η, neg_le_neg hηR⟩ (neg_le_neg hη)
  refine ⟨(hratio η hηR).trans_le ((div_le_iff₀ (hmpos η hηR)).mpr ?_), ?_⟩
  · simpa only [hM η hηR] using hb
  · rw [((hA β).2.2.2.2 ⟨-η, neg_le_neg hηR⟩).1,
      ((hA β).2.2.2.2 ⟨-η, neg_le_neg hηR⟩).2, neg_div,
      mul_div_mul_left _ _ (hA β).1.ne']
    have hs' : |E (β, jone) ⟨-η, neg_le_neg hηR⟩ / D (β, jone) ⟨-η, neg_le_neg hηR⟩ -
        (sqrt (β : ℝ) * η - (sqrt (β : ℝ) - 1) / 2 / η)| ≤ C / η ^ 3 := by
      simpa only [abs_neg, abs_of_nonneg (zero_le_one.trans (hY.trans hη))] using hs
    exact calc
      _ = |-(E (β, jone) ⟨-η, neg_le_neg hηR⟩ / D (β, jone) ⟨-η, neg_le_neg hηR⟩ -
          (sqrt (β : ℝ) * η - (sqrt (β : ℝ) - 1) / 2 / η))| := congrArg abs (by ring)
      _ = |E (β, jone) ⟨-η, neg_le_neg hηR⟩ / D (β, jone) ⟨-η, neg_le_neg hηR⟩ -
          (sqrt (β : ℝ) * η - (sqrt (β : ℝ) - 1) / 2 / η)| := abs_neg _
      _ ≤ C / η ^ 3 := hs'

end GiantVortex.InterfaceWKB
end
