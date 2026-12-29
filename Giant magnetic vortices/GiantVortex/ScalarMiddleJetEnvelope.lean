module

public import GiantVortex.ScalarAwayOriginCoefficient
public import GiantVortex.CoreScalarJetEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar equation converts a linear magnetic bound into a polynomial second-jet envelope. -/

public section
namespace GiantVortex.RadialOrigin

theorem scalar_middle_jet_envelope {r f v z Γ β η E G : ℝ}
    (hr : 1 ≤ r) (hf : 0 ≤ f) (hf1 : f ≤ 1) (hβ : 0 ≤ β) (hβ4 : β ≤ 4)
    (hη : 0 ≤ η) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (heq : z + v / r = (Γ ^ 2 + β * (f ^ 2 - 1)) * f)
    (hfirst : f + |v| / (1 + η) ≤ E) (hmag : |Γ| ≤ G * (1 + η)) :
    |(1 + η ^ 2) * f| ≤ (1 + η) ^ 2 * E ∧
      |z| ≤ (G ^ 2 + 5) * (1 + η) ^ 2 * E := by
  have hc : |Γ ^ 2 + β * (f ^ 2 - 1)| ≤ Γ ^ 2 + β := by
    simpa using scalar_radial_coefficient_abs_le (n := Γ) (r := 1) (a := 1) hβ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hf1
  have hv := core_value_and_first_bounds (R := η) (r := 0) hf hE (le_refl 0) hη
    (by simpa only [sub_zero] using hfirst)
  have hs := core_second_bound (R := η) (r := 0) hf hE (add_nonneg (sq_nonneg Γ) hβ)
    (le_refl 0) hη (by simpa only [sub_zero] using hfirst)
    (second_jet_abs_le_of_radial_equation hr hf heq hc)
  have hm : Γ ^ 2 ≤ G ^ 2 * (1 + η) ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg Γ) (mul_nonneg hG (add_nonneg zero_le_one hη))).mpr hmag
  have hcoef : 1 + η + (Γ ^ 2 + β) ≤ (G ^ 2 + 5) * (1 + η) ^ 2 := by
    nlinarith only [hm, hβ4, hη, sq_nonneg η]
  have hw : |(1 + η ^ 2) * f| ≤ (1 + η) ^ 2 * E :=
    (abs_of_nonneg (mul_nonneg (add_nonneg zero_le_one (sq_nonneg η)) hf)).trans_le
      (mul_le_mul (by nlinarith only [hη] : 1 + η ^ 2 ≤ (1 + η) ^ 2)
        hv.1 hf (sq_nonneg (1 + η)))
  exact ⟨hw, hs.trans (mul_le_mul_of_nonneg_right hcoef hE)⟩

theorem magnetic_bound_of_core_error {N R η Γ C K e : ℝ}
    (hN : 0 ≤ N) (hR : 0 < R) (hη : 0 ≤ η) (hηR : η ≤ R)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (he : e ≤ 1) (hscale : N ≤ K * R ^ 2)
    (herr : |Γ - (2 * N / R ^ 2) * η| ≤ C * (η ^ 2 / R + e / (1 + η))) :
    |Γ| ≤ (C + 2 * K) * (1 + η) := by
  have hratio : η ^ 2 / R ≤ η := (div_le_iff₀ hR).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hηR hη])
  have hediv : e / (1 + η) ≤ 1 :=
    (div_le_iff₀ (show 0 < 1 + η by linarith only [hη])).mpr (by linarith only [he, hη])
  have hb : 2 * N / R ^ 2 ≤ 2 * K :=
    (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by nlinarith only [hscale])
  have herr' := herr.trans (mul_le_mul_of_nonneg_left (add_le_add hratio hediv) hC)
  have hbase : |2 * N / R ^ 2 * η| ≤ 2 * K * (1 + η) :=
    (abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN)
      (sq_nonneg R)) hη)).trans_le
      ((mul_le_mul_of_nonneg_right hb hη).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK)))
  have htri : |Γ| ≤ |Γ - (2 * N / R ^ 2) * η| + |(2 * N / R ^ 2) * η| := by
    simpa only [sub_zero] using abs_sub_le Γ ((2 * N / R ^ 2) * η) 0
  exact (htri.trans (add_le_add herr' hbase)).trans_eq (by ring)

end GiantVortex.RadialOrigin
end
