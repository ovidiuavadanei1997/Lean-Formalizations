module

public import GiantVortex.Frozen.ExteriorEntryV1
public import GiantVortex.ExteriorBesselParameterDomain
public import GiantVortex.ExteriorBesselPolynomialSources
public import GiantVortex.RadialMagneticNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Physical reduced-rate source estimates from the certified entry lemma.
The fixed cutoff and all constants precede the coupling and every minimizer.
No sharp weighted carrier membership or coefficient existence is assumed. -/

public section
open Set
namespace GiantVortex.RadialExterior

private theorem weighted_jet_pointwise {G H : ℝ → ℝ} {a b K C : ℝ}
    (hb : ∀ j : ℕ, j ≤ 2 → BddAbove
      ((fun y : ℝ => Real.exp (a * (y - K)) * |iteratedDeriv j G y| +
        Real.exp (b * (y - K)) * |iteratedDeriv j H y|) '' Ici K))
    (hs : (∑ j ∈ Finset.range 3, sSup
      ((fun y : ℝ => Real.exp (a * (y - K)) * |iteratedDeriv j G y| +
        Real.exp (b * (y - K)) * |iteratedDeriv j H y|) '' Ici K)) ≤ C)
    {j : ℕ} (hj : j ≤ 2) {y : ℝ} (hy : K ≤ y) :
    Real.exp (a * (y - K)) * |iteratedDeriv j G y| +
      Real.exp (b * (y - K)) * |iteratedDeriv j H y| ≤ C := by
  let S : ℕ → Set ℝ := fun i =>
    (fun t : ℝ => Real.exp (a * (t - K)) * |iteratedDeriv i G t| +
      Real.exp (b * (t - K)) * |iteratedDeriv i H t|) '' Ici K
  have hnonneg : ∀ i ∈ Finset.range 3, 0 ≤ sSup (S i) := by
    intro i hi
    have hi2 : i ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hp := le_csSup (hb i hi2) (show
      Real.exp (a * (K - K)) * |iteratedDeriv i G K| +
        Real.exp (b * (K - K)) * |iteratedDeriv i H K| ∈ S i from
          ⟨K, le_rfl, rfl⟩)
    exact (add_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans hp
  have hp := le_csSup (hb j hj) (show
    Real.exp (a * (y - K)) * |iteratedDeriv j G y| +
      Real.exp (b * (y - K)) * |iteratedDeriv j H y| ∈ S j from ⟨y, hy, rfl⟩)
  exact hp.trans ((Finset.single_le_sum hnonneg
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hs)

private theorem remove_fixed_shift {a K C t v : ℝ}
    (hK : 0 ≤ K) (ha : a ≤ 4) (hC : 0 ≤ C)
    (h : Real.exp (a * (t - K)) * |v| ≤ C) :
    |Real.exp (a * t) * v| ≤ C * Real.exp (4 * K) := by
  rw [abs_mul, Real.abs_exp]
  calc
    Real.exp (a * t) * |v| =
        Real.exp (a * K) * (Real.exp (a * (t - K)) * |v|) := by
      rw [← mul_assoc, ← Real.exp_add, show a * K + a * (t - K) = a * t by ring]
    _ ≤ Real.exp (a * K) * C := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp (4 * K) * C := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hK)) hC
    _ = _ := mul_comm _ _

/-- Fix one entry basepoint before every coupling, degree and full minimizer.
Only that fixed shift is absorbed into the common reduced-jet bound. -/
theorem exists_uniform_physical_reduced_jets
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let G : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
          let H : ℝ → ℝ := fun y => 1 - U.1 (R + y)
          ∀ y : ℝ, K ≤ y → ∀ j : ℕ, j ≤ 2 →
            |Real.exp ((Real.sqrt 2 - ρ) * y) * iteratedDeriv j G y| ≤ M ∧
            |Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * y) * iteratedDeriv j H y| ≤ M := by
  obtain ⟨_, K, hK, C, hC, hentry⟩ := exterior_entry J hJ hJo ρ hρ hgap
  obtain ⟨N, hN, hbound⟩ := hentry K le_rfl
  refine ⟨K, hK, C * Real.exp (4 * K), mul_pos hC (Real.exp_pos _), N, hN, ?_⟩
  intro β hβ n hn U hU hmin R G H y hy j hj
  obtain ⟨hb, hs⟩ := hbound β hβ n hn U hU hmin
  have hp := weighted_jet_pointwise hb hs hj hy
  have hg : Real.exp ((Real.sqrt 2 - ρ) * (y - K)) * |iteratedDeriv j G y| ≤ C :=
    (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans hp
  have hh : Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * (y - K)) *
      |iteratedDeriv j H y| ≤ C :=
    (le_add_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans hp
  obtain ⟨_, hm4, _, hμ4, _⟩ := exterior_bessel_rate_margins J hρ hgap β hβ
  exact ⟨remove_fixed_shift (zero_le_one.trans hK)
      ((sub_le_self _ hρ.le).trans hm4) hC.le hg,
    remove_fixed_shift (zero_le_one.trans hK)
      ((sub_le_self _ hρ.le).trans hμ4) hC.le hh⟩

/-- The retained four-rho gap improves actual reduced value bounds to the
printed surplus two-rho forcing rates, without sharp weighted membership. -/
theorem forcing_of_reduced_values (β : Ioo (0 : ℝ) 4) {ρ M t x h : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hgap : 4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
      (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))))
    (hx : |Real.exp ((Real.sqrt 2 - ρ) * t) * x| ≤ M)
    (hh : |Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * t) * h| ≤ M) :
    Real.exp ((Real.sqrt 2 + 2 * ρ) * t) * |-4 * x * h + 2 * x * h ^ 2| ≤
      4 * M ^ 2 + 2 * M ^ 3 ∧
    Real.exp ((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * t) *
      |-(x ^ 2 - x ^ 2 * h + 3 * (β : ℝ) * h ^ 2 - (β : ℝ) * h ^ 3)| ≤
      13 * M ^ 2 + 5 * M ^ 3 := by
  obtain ⟨hμ, hmμ⟩ := lt_min_iff.mp hgap
  have ha := ExteriorPolynomial.magnetic_bound_of_scaled
    (ρ := 3 * ρ) (Y := 0) hx hh
    (by linarith only [hμ]) (by linarith only [hμ, hρ]) ht
  have hb := ExteriorPolynomial.scalar_bound_of_scaled
    (ρ := 3 * ρ) (Y := 0) hx hh β.property.1.le
    (by linarith only [hmμ]) (by linarith only [hmμ, hμ, hρ])
    (by linarith only [hμ]) (by linarith only [hμ, hρ]) ht
  simp only [mul_zero, Real.exp_zero, mul_one,
    show Real.sqrt 2 - ρ + 3 * ρ = Real.sqrt 2 + 2 * ρ by ring] at ha
  simp only [mul_zero, Real.exp_zero, mul_one,
    show Real.sqrt (2 * (β : ℝ)) - ρ + 3 * ρ =
      Real.sqrt (2 * (β : ℝ)) + 2 * ρ by ring] at hb
  refine ⟨ha, ?_⟩
  rw [abs_neg]
  calc
    _ ≤ M ^ 2 * (1 + 3 * (β : ℝ)) + M ^ 3 * (1 + (β : ℝ)) := hb
    _ ≤ M ^ 2 * 13 + M ^ 3 * 5 :=
      add_le_add (mul_le_mul_of_nonneg_left
        (by linarith only [β.property.2] : 1 + 3 * (β : ℝ) ≤ 13) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left
          (by linarith only [β.property.2] : 1 + (β : ℝ) ≤ 5) (pow_nonneg hM _))
    _ = _ := by ring

/-- Exact normalization of the two signed raw source polynomials. -/
theorem signed_source_normalizations (n u a h β : ℝ) :
    let G := n / u * a
    n / u * (-4 * a * h + 2 * a * h ^ 2) = -4 * G * h + 2 * G * h ^ 2 ∧
      -(n ^ 2 / u ^ 2 * a ^ 2) + n ^ 2 / u ^ 2 * a ^ 2 * h -
        3 * β * h ^ 2 + β * h ^ 3 =
      -(G ^ 2 - G ^ 2 * h + 3 * β * h ^ 2 - β * h ^ 3) := by
  dsimp only
  constructor
  · simpa only [div_mul_eq_mul_div] using
      RadialMagneticNormalization.normalize_nonlinear_source n u a h
  · simp only [mul_pow, div_pow]
    ring

/-- Actual physical reduced jets and signed forcing estimates share one fixed
basepoint and degree threshold, chosen before every coupling and full minimizer. -/
theorem exists_uniform_physical_source_bounds
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let G : ℝ → ℝ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
          let H : ℝ → ℝ := fun y => 1 - U.1 (R + y)
          let Fmag : ℝ → ℝ := fun y => (n : ℝ) / (R + y) *
            (-4 * U.2 (R + y) * H y + 2 * U.2 (R + y) * H y ^ 2)
          let Fscalar : ℝ → ℝ := fun y =>
            -((n : ℝ) ^ 2 / (R + y) ^ 2 * U.2 (R + y) ^ 2) +
              (n : ℝ) ^ 2 / (R + y) ^ 2 * U.2 (R + y) ^ 2 * H y -
              3 * (β : ℝ) * H y ^ 2 + (β : ℝ) * H y ^ 3
          (∀ y : ℝ, K ≤ y → ∀ j : ℕ, j ≤ 2 →
            |Real.exp ((Real.sqrt 2 - ρ) * y) * iteratedDeriv j G y| ≤ M ∧
            |Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * y) * iteratedDeriv j H y| ≤ M) ∧
          ∀ y : ℝ, K ≤ y →
            Real.exp ((Real.sqrt 2 + 2 * ρ) * y) * |Fmag y| ≤ C ∧
            Real.exp ((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * y) * |Fscalar y| ≤ C := by
  obtain ⟨K, hK, M, hM, N, hN, hjets⟩ :=
    exists_uniform_physical_reduced_jets J hJ hJo ρ hρ hgap
  have hC : 0 < 13 * M ^ 2 + 5 * M ^ 3 := by positivity
  have hcoef : 4 * M ^ 2 + 2 * M ^ 3 ≤ 13 * M ^ 2 + 5 * M ^ 3 := by
    nlinarith only [sq_nonneg M, pow_nonneg hM.le 3]
  refine ⟨K, hK, M, hM, 13 * M ^ 2 + 5 * M ^ 3, hC, N, hN, ?_⟩
  intro β hβ n hn U hU hmin R G H Fmag Fscalar
  refine ⟨hjets β hβ n hn U hU hmin, ?_⟩
  intro y hy
  have hvalues : |Real.exp ((Real.sqrt 2 - ρ) * y) * G y| ≤ M ∧
      |Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * y) * H y| ≤ M := by
    simpa only [iteratedDeriv_zero] using
      hjets β hβ n hn U hU hmin y hy 0 (by decide)
  obtain ⟨ha, hb⟩ := forcing_of_reduced_values β hρ hM.le
    ((zero_le_one.trans hK).trans hy)
    (exterior_bessel_gap_pointwise J hgap β hβ) hvalues.1 hvalues.2
  have hmag : Fmag y = -4 * G y * H y + 2 * G y * H y ^ 2 :=
    (signed_source_normalizations (n : ℝ) (R + y) (U.2 (R + y)) (H y) (β : ℝ)).1
  have hscalar : Fscalar y =
      -(G y ^ 2 - G y ^ 2 * H y + 3 * (β : ℝ) * H y ^ 2 - (β : ℝ) * H y ^ 3) :=
    (signed_source_normalizations (n : ℝ) (R + y) (U.2 (R + y)) (H y) (β : ℝ)).2
  rw [hmag, hscalar]
  exact ⟨ha.trans hcoef, hb⟩

end GiantVortex.RadialExterior
end
