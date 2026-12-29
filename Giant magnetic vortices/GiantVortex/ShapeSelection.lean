module

public import GiantVortex.RadialRecessiveFiniteBounds
public import GiantVortex.RadialUniformRadiusEventually
public import GiantVortex.MovingPowerGaussianAbsorption
public import GiantVortex.RecessiveRelativeBounds
public import GiantVortex.RecessiveCoefficientLower
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.Shape

/-- Reassemble Lemma 5.3 with a freely increased initial degree. This lets
the frame construction and the Wronskian projection use the same domain. -/
theorem selection_on_common_domain :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L → ∃ C_L : ℝ, 0 < C_L ∧
      ∀ α αhat : Ioo (0 : ℝ) 1, (α : ℝ) < (αhat : ℝ) →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ hN : 2 ≤ N,
          ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
          ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
          ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
            radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let M : J → Ici N → ℝ := fun β n => R β n ^ (α : ℝ)
          let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
          let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
          let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
          let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
            (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
          let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
          let p : J → Ici N → ℝ → ℝ := fun β n η =>
            Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
          let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
          let D : J → Ici N → ℝ → ℝ := fun β n η =>
            (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
          let G : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
          ∀ d g : J → Ici N → ℝ → ℝ,
          (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧ ContDiffOn ℝ 2 (g β n) (I β n)) →
          (∀ (β : J) (n : Ici N) η, η ∈ I β n →
            derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
            derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
          (∀ (β : J) (n : Ici N),
            d β n (T β n) = D β n (T β n) ∧
            derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
            derivWithin (g β n) (I β n) L * G β n L =
                g β n L * derivWithin (G β n) (I β n) L ∧
            d β n L * derivWithin (g β n) (I β n) L -
                derivWithin (d β n) (I β n) L * g β n L = 1) →
          let A : J → Ici N → ℝ := fun β n =>
            Ψ β n L * derivWithin (g β n) (I β n) L -
              derivWithin (Ψ β n) (I β n) L * g β n L
          let B : J → Ici N → ℝ := fun β n =>
            d β n L * derivWithin (Ψ β n) (I β n) L -
              derivWithin (d β n) (I β n) L * Ψ β n L
          (∀ (β : J) (n : Ici N),
            L < M β n ∧ M β n < T β n ∧ T β n < R β n ∧
            (∀ η ∈ I β n,
              0 < p β n η ∧ 0 < d β n η ∧ 0 < g β n η ∧
              Ψ β n η = A β n * d β n η + B β n * g β n η) ∧
            |B β n| * g β n L ≤ C * Real.exp (-S β n (T β n)) * Real.exp (-c * T β n ^ 2)) ∧
          (∀ A_lim : J → ℝ,
            (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
              |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| < ε) →
            (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ |A_lim β|) →
            ∃ N₂ : ℕ, ∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
              sSup ((fun η => |B β n| * g β n η / (|A β n| * d β n η)) '' Icc L (M β n)) ≤
                C_L * Real.exp (-c * T β n ^ 2 + C * M β n ^ 2)) := by
  intro J hJ hJord
  obtain ⟨L₀, hL₀, c₀, hc₀, K, hK, hfinite⟩ := RadialFiniteWeber.exists_recessive_finite_bounds J hJ hJord
  let c := c₀ / 2
  let C := 2 * K + 1
  have hc : 0 < c := half_pos hc₀
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hK]
  have hC : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨L₀, zero_lt_one.trans_le hL₀, c, hc, C, hC, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := hL₀.trans hL
  refine ⟨16 * C, by positivity, ?_⟩
  intro α αhat hα
  obtain ⟨Nf, _hNf, hfinite⟩ := hfinite αhat L hL
  have hlarge : ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ L < R ^ (α : ℝ) ∧
      12 * K ^ 3 * R ^ 2 * Real.exp (-c₀ * (R ^ (αhat : ℝ)) ^ 2) ≤
        Real.exp (-c * (R ^ (αhat : ℝ)) ^ 2) := by
    filter_upwards [RadialFiniteWeber.eventually_moving_data_window (α : ℝ) L 1 α.property.1 α.property.2,
      GaussianPolynomialAbsorption.eventually_moving_gaussian_absorption (12 * K ^ 3) 2
        (show c < c₀ by dsimp only [c]; linarith only [hc₀]) αhat.property.1] with R hwin hgauss
    exact ⟨hwin.1, hwin.2.1, by simpa only [Real.rpow_two] using hgauss⟩
  obtain ⟨Nr, _, hrad⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ hlarge
  refine ⟨max Nf Nr, ?_⟩
  intro N hcut hN U hU hmin R M T I Φ Γ Ψ p S D G d g hreg hODE hnorm A B
  have hF := fun (β : J) (n : Ici N) =>
    hfinite β.1 β.2 n.1 ((le_max_left _ _).trans (hcut.trans n.2)) (U β n) (hU β n) (hmin β n)
      (d β n) (g β n) (hreg β n).1 (hreg β n).2 (hODE β n) (hnorm β n)
  have hR := fun (β : J) (n : Ici N) =>
    hrad β.1 β.2 n.1 ((le_max_right _ _).trans (hcut.trans n.2)) (U β n) (hU β n) (hmin β n)
  have hMT : ∀ (β : J) (n : Ici N), M β n < T β n := fun β n =>
    Real.rpow_lt_rpow_of_exponent_lt (by linarith only [(hR β n).1] : 1 < R β n) hα
  have habs : ∀ (β : J) (n : Ici N), |B β n| * g β n L ≤
      C * Real.exp (-S β n (T β n)) * Real.exp (-c * T β n ^ 2) := by
    intro β n
    calc
      _ ≤ 12 * K ^ 3 * R β n ^ 2 * Real.exp (-S β n (T β n)) * Real.exp (-c₀ * T β n ^ 2) :=
        (hF β n).2.2.2.2
      _ = Real.exp (-S β n (T β n)) * (12 * K ^ 3 * R β n ^ 2 * Real.exp (-c₀ * T β n ^ 2)) := by ring
      _ ≤ Real.exp (-S β n (T β n)) * Real.exp (-c * T β n ^ 2) :=
        mul_le_mul_of_nonneg_left (hR β n).2.2 (Real.exp_pos _).le
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hC1
          (mul_nonneg (Real.exp_pos (-S β n (T β n))).le (Real.exp_pos (-c * T β n ^ 2)).le)
        simpa only [one_mul, mul_assoc] using h
  refine ⟨?_, ?_⟩
  · intro β n
    refine ⟨(hR β n).2.1, hMT β n, (hF β n).2.1, ?_, habs β n⟩
    intro η hη
    obtain ⟨hp, _, hd, hg, hrep, _⟩ := (hF β n).2.2.2.1 η hη
    exact ⟨zero_lt_one.trans_le hp, hd, hg, hrep⟩
  intro Alim hconv hsep
  obtain ⟨a, ha, hsep⟩ := hsep
  obtain ⟨N₁, hconv⟩ := hconv (a / 2) (half_pos ha)
  have hroot : ∀ᶠ R : ℝ in atTop, 4 * Real.sqrt (K * L) / a ≤ Real.sqrt R :=
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N₂, _, hroot⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ hroot
  refine ⟨max N₁ N₂, ?_⟩
  intro β n hn
  have hclose := hconv β n ((le_max_left _ _).trans hn)
  have hsR : 0 < Real.sqrt (R β n) := Real.sqrt_pos.mpr (by linarith only [(hR β n).1])
  have hlower := RecessiveSelection.scaled_coefficient_lower hsR (hsep β) hclose
  have hslarge : 4 * Real.sqrt (K * L) / a ≤ Real.sqrt (R β n) :=
    hroot β.1 β.2 n.1 ((le_max_right _ _).trans hn) (U β n) (hU β n) (hmin β n)
  have hAlower : 2 * Real.sqrt (K * L) ≤ |A β n| := by
    have h := (div_le_iff₀ ha).mp hslarge
    nlinarith only [h, hlower]
  have hleft : L ∈ I β n := ⟨le_rfl, (hF β n).1.le⟩
  obtain ⟨hpL, hpLupper, hdLpos, hgLpos, _, hdLlo, hdLhi, hgLlo, _⟩ := (hF β n).2.2.2.1 L hleft
  have hdLmodel : (Real.sqrt (p β n L))⁻¹ / 2 ≤ d β n L := by
    simpa only [D, S, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] using hdLlo
  have hAL : 1 ≤ |A β n| * d β n L :=
    (RecessiveSelection.endpoint_amplitude_lower (zero_lt_one.trans_le hpL) hpLupper hdLmodel).trans
      (mul_le_mul_of_nonneg_right hAlower hdLpos.le)
  apply csSup_le ((nonempty_Icc.mpr (hR β n).2.1.le).image _)
  rintro _ ⟨η, hη, rfl⟩
  have hηI : η ∈ I β n := ⟨hη.1, hη.2.trans (hMT β n).le⟩
  obtain ⟨hpη, _, hdpos, hgpos, _, hdlo, _, _, hghi⟩ := (hF β n).2.2.2.1 η hηI
  have hDpos : 0 < D β n η :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hpη))) (Real.exp_pos _)
  have hGpos : 0 < G β n η :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hpη))))
      (Real.exp_pos _)
  have hGLpos : 0 < G β n L :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hpL))))
      (Real.exp_pos _)
  have hmodel : G β n η * D β n L = Real.exp (2 * S β n η) * G β n L * D β n η := by
    simpa only [D, G, S, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] using
      (RecessiveSelection.model_growth_identity (p := p β n η) (pL := p β n L) (s := S β n η))
  have hgrowth := RecessiveSelection.frame_growth_comparison hDpos hGpos hGLpos
    (Real.exp_pos _).le hdlo hghi hdLhi hgLlo hdLpos.le hmodel
  have hquot := RecessiveSelection.relative_pointwise_bound hdpos hdLpos
    (by positivity) (by positivity) hAL (habs β n) hgrowth
  have hST : 0 ≤ S β n (T β n) := intervalIntegral.integral_nonneg (hF β n).1.le
    (fun s hs => zero_le_one.trans ((hF β n).2.2.2.1 s hs).1)
  have hSη := RecessiveSelection.action_bounds (zero_le_one.trans hL1) (zero_le_one.trans hK)
    (hMT β n).le hη (hF β n).2.2.1.continuousOn
    (fun s hs => zero_le_one.trans ((hF β n).2.2.2.1 s hs).1)
    (fun s hs => ((hF β n).2.2.2.1 s hs).2.1)
  calc
    |B β n| * g β n η / (|A β n| * d β n η) ≤
        (16 * Real.exp (2 * S β n η)) *
          (C * Real.exp (-S β n (T β n)) * Real.exp (-c * T β n ^ 2)) := hquot
    _ = 16 * C * Real.exp (2 * S β n η + (-S β n (T β n)) + (-c * T β n ^ 2)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ 16 * C * Real.exp (-c * T β n ^ 2 + C * M β n ^ 2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      dsimp only [C]
      nlinarith only [hST, hSη.2, sq_nonneg (M β n)]

end GiantVortex.Shape
end
