module

public import GiantVortex.RadialMagneticJetBounds
public import GiantVortex.CoreMagneticSecondBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One common coefficient for scalar, remainder and magnetic jets.
All analytic inputs are explicit; minimizer wrappers must supply them. -/

public section
open Set
namespace GiantVortex.RadialCore

theorem exists_common_core_jet_constant (K S Q : ℝ) (hK : 0 ≤ K) (hS : 0 ≤ S) (hQ : 0 ≤ Q) :
    ∃ C > 0, ∀ (φ a : ℝ → ℝ) (n R η E : ℝ),
      ContDiffOn ℝ 2 a (Ioi 0) → 0 ≤ n → 1 ≤ R → 0 ≤ η → η ≤ R / 2 →
      n ≤ K * R ^ 2 → 0 ≤ E → E ≤ 1 → 0 ≤ φ (R - η) → 0 ≤ a (R - η) →
      (deriv (deriv a) (R - η) - (R - η)⁻¹ * deriv a (R - η) =
        2 * a (R - η) * (φ (R - η)) ^ 2) →
      let Φ : ℝ → ℝ := fun t => φ (R - t)
      let Γ : ℝ → ℝ := fun t => n / (R - t) * a (R - t)
      let q : ℝ → ℝ := fun r => a r - (1 - r ^ 2 / R ^ 2)
      Φ η + |deriv Φ η| / (1 + η) ≤ S * E →
      0 ≤ q (R - η) → q (R - η) ≤ Q * E / (R * (1 + η)) →
      |deriv q (R - η)| ≤ Q * E / R →
      Φ η + |deriv Φ η| / (1 + η) ≤ C * E ∧
      0 ≤ q (R - η) ∧ q (R - η) ≤ C * E / (R * (1 + η)) ∧
      |deriv q (R - η)| ≤ C * E / R ∧
      |Γ η - (2 * n / R ^ 2) * η| ≤ C * (η ^ 2 / R + E / (1 + η)) ∧
      |deriv Γ η - 2 * n / R ^ 2| ≤ C * (η / R + E) ∧
      |deriv (deriv Γ) η| ≤ C * (1 / R + η / R ^ 2 + (1 + η) * E) := by
  let G : ℝ := 2 * K * (2 + Q)
  let H : ℝ := 10 * K + 6 * K * Q
  let M : ℝ := 2 * H + 4 * G + 2 * G * S ^ 2
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let C : ℝ := 1 + S + Q + (2 * K + 2 * K * Q) + (8 * K + 6 * K * Q) + M
  have hC : 0 < C := by dsimp [C]; positivity
  have hSC : S ≤ C := by dsimp [C]; nlinarith only [hQ,hK,hM,mul_nonneg hK hQ]
  have hQC : Q ≤ C := by dsimp [C]; nlinarith only [hS,hK,hM,mul_nonneg hK hQ]
  have hMC : M ≤ C := by dsimp [C]; nlinarith only [hS,hQ,hK,mul_nonneg hK hQ]
  have h2C : 2 * K ≤ C := by dsimp [C]; nlinarith only [hS,hQ,hK,hM,mul_nonneg hK hQ]
  have h2QC : 2 * K * Q ≤ C := by dsimp [C]; nlinarith only [hS,hQ,hK,hM,mul_nonneg hK hQ]
  have h8C : 8 * K ≤ C := by dsimp [C]; nlinarith only [hS,hQ,hK,hM,mul_nonneg hK hQ]
  have h6QC : 6 * K * Q ≤ C := by dsimp [C]; nlinarith only [hS,hQ,hK,hM,mul_nonneg hK hQ]
  refine ⟨C, hC, ?_⟩
  intro φ a n R η E ha hn hR hη hhalf hscale hE hE1 hφ0 ha0 heq
  dsimp only
  intro hscalar hq0 hq hd
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hu : 0 < R - η := by linarith only [hR0,hhalf]
  have hw : 0 < 1 + η := by linarith only [hη]
  obtain ⟨hvalue, hfirst, hΓ, hΓ'⟩ := magnetic_jets_of_sharp_remainder ha hn hR hη hhalf hscale hQ hE hE1 ha0 hq0 hq hd
  have hφ : φ (R - η) ≤ S * E := by
    have hp : 0 ≤ |deriv (fun t => φ (R - t)) η| / (1 + η) := div_nonneg (abs_nonneg _) hw.le
    linarith only [hscalar,hp]
  have hφsq : (φ (R - η)) ^ 2 ≤ S ^ 2 * E := by
    have he : E ^ 2 ≤ E := by nlinarith only [mul_le_mul_of_nonneg_left hE1 hE]
    calc
      _ ≤ (S * E) ^ 2 := pow_le_pow_left₀ hφ0 hφ 2
      _ = S ^ 2 * E ^ 2 := mul_pow S E 2
      _ ≤ S ^ 2 * E := mul_le_mul_of_nonneg_left he (sq_nonneg S)
  have hsecond := magnetic_second_bound_of_equation hR hη hhalf hG hH (sq_nonneg S) hE hΓ hΓ' hφsq
    (RadialTranslationCalculus.reflected_gauge_equation (n := n) ha hu heq)
  refine ⟨hscalar.trans (mul_le_mul_of_nonneg_right hSC hE), hq0,
    hq.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQC hE) (mul_pos hR0 hw).le),
    hd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQC hE) hR0.le), ?_, ?_, ?_⟩
  · apply hvalue.trans
    calc
      _ = (2 * K) * (η ^ 2 / R) + (2 * K * Q) * (E / (1 + η)) := by ring
      _ ≤ C * (η ^ 2 / R) + C * (E / (1 + η)) := add_le_add
        (mul_le_mul_of_nonneg_right h2C (div_nonneg (sq_nonneg η) hR0.le))
        (mul_le_mul_of_nonneg_right h2QC (div_nonneg hE hw.le))
      _ = _ := by ring
  · apply hfirst.trans
    calc
      _ = (8 * K) * (η / R) + (6 * K * Q) * E := by ring
      _ ≤ C * (η / R) + C * E := add_le_add
        (mul_le_mul_of_nonneg_right h8C (div_nonneg hη hR0.le))
        (mul_le_mul_of_nonneg_right h6QC hE)
      _ = _ := by ring
  · exact hsecond.trans (mul_le_mul_of_nonneg_right hMC (by positivity))

end GiantVortex.RadialCore
end
