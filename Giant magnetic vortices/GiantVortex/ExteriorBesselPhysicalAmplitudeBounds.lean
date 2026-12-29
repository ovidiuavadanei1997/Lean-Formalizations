module

public import GiantVortex.ExteriorBesselPhysicalCoefficientLimits
public import GiantVortex.Frozen.ExteriorMagneticCoefficientV1
public import GiantVortex.Frozen.ExteriorScalarCoefficientV1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform renormalized physical amplitudes at a fixed common parameter cutoff.
The normalized magnetic coordinate is n times the raw amplitude coordinate. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialExterior

/-- The moving radial factor has a uniform affine bound from radius one. -/
theorem radial_sqrt_factor_le_affine {R t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    (R + t) / (Real.sqrt R * Real.sqrt (R + t)) ≤ 1 + t := by
  have hu : 0 ≤ R + t := add_nonneg (zero_le_one.trans hR) ht
  calc
    (R + t) / (Real.sqrt R * Real.sqrt (R + t)) =
        ((R + t) / Real.sqrt (R + t)) / Real.sqrt R := by
      rw [div_div, mul_comm (Real.sqrt (R + t)) (Real.sqrt R)]
    _ = Real.sqrt (R + t) / Real.sqrt R := by rw [Real.div_sqrt]
    _ = Real.sqrt ((R + t) / R) := (Real.sqrt_div hu R).symm
    _ ≤ 1 + t := by
      have hb := RadialKernelEnvelope.sqrt_ratio_le_affine hR (le_add_of_nonneg_right ht)
      linarith only [hb]

/-- Renormalization cancels the growing-mode exponential with a decaying factor. -/
theorem renormalized_growing_product_bound {q c R t D C v F : ℝ}
    (hR : 1 ≤ R) (ht : 0 ≤ t) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hv : |v| ≤ D * Real.exp (q * (R + t)) / Real.sqrt (R + t))
    (hF : |F| ≤ C * Real.exp (-((q + c) * t))) :
    (Real.exp (-q * R) / Real.sqrt R) * |(R + t) * v * F| ≤
      D * C * (1 + t) * Real.exp (-c * t) := by
  have hu : 0 ≤ R + t := add_nonneg (zero_le_one.trans hR) ht
  have he : Real.exp (-q * R) * Real.exp (q * (R + t)) *
      Real.exp (-((q + c) * t)) = Real.exp (-c * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((Real.exp (-q * R) / Real.sqrt R) * (R + t)) * (|v| * |F|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu]
      ring
    _ ≤ ((Real.exp (-q * R) / Real.sqrt R) * (R + t)) *
        ((D * Real.exp (q * (R + t)) / Real.sqrt (R + t)) *
          (C * Real.exp (-((q + c) * t)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hv hF (abs_nonneg F) (by positivity))
        (by positivity)
    _ = D * C * ((R + t) / (Real.sqrt R * Real.sqrt (R + t))) *
        (Real.exp (-q * R) * Real.exp (q * (R + t)) * Real.exp (-((q + c) * t))) := by
      ring
    _ = D * C * ((R + t) / (Real.sqrt R * Real.sqrt (R + t))) *
        Real.exp (-c * t) := by rw [he]
    _ ≤ D * C * (1 + t) * Real.exp (-c * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (radial_sqrt_factor_le_affine hR ht) (mul_nonneg hD hC))
        (Real.exp_pos _).le

/-- An unshifted affine exponential envelope has a cutoff-uniform finite mass. -/
theorem affine_tail_bound_from_zero {c K D : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hf : ContinuousOn f (Ici K))
    (hb : ∀ t ∈ Ici K, |f t| ≤ D * (1 + t) * Real.exp (-c * t)) :
    |∫ t in Ici K, f t| ≤ D * (1 + K) * (1 / c + 1 / c ^ 2) := by
  apply (affine_exponential_dominated_tail hc hK (mul_nonneg hD (by linarith)) hf ?_).2
  intro t ht
  have htk : 0 ≤ 1 + t - K := by linarith only [show K ≤ t from ht]
  have hp : 1 + t ≤ (1 + K) * (1 + t - K) := by
    nlinarith only [mul_nonneg hK (sub_nonneg.mpr ht)]
  have he : Real.exp (-c * t) ≤ Real.exp (-c * (t - K)) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hc.le hK])
  calc
    |f t| ≤ D * (1 + t) * Real.exp (-c * t) := hb t ht
    _ ≤ (D * ((1 + K) * (1 + t - K))) * Real.exp (-c * (t - K)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hD) he (Real.exp_pos _).le (by positivity)
    _ = D * (1 + K) * (1 + t - K) * Real.exp (-c * (t - K)) := by ring

/-- The actual cutoff formula bounds one renormalized coefficient uniformly in R. -/
theorem renormalized_coefficient_bound {q ρ R K D M C L : ℝ}
    {f g F : ℝ → ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hf : |f K| ≤ M * Real.exp (-((q - ρ) * K)))
    (hdf : |deriv f K| ≤ M * Real.exp (-((q - ρ) * K)))
    (hg : ContinuousOn g (Ici K)) (hF : ContinuousOn F (Ici K))
    (hmode : ∀ t ∈ Ici K,
      |g t| ≤ D * Real.exp (q * (R + t)) / Real.sqrt (R + t) ∧
      |deriv g t| ≤ D * Real.exp (q * (R + t)) / Real.sqrt (R + t))
    (hforce : ∀ t ∈ Ici K, |F t| ≤ C * Real.exp (-((q + 2 * ρ) * t)))
    (hd : ∀ t ∈ Ici K, HasDerivAt
      (fun z => (R + z) * (f z * deriv g z - deriv f z * g z))
      (-(R + t) * F t * g t) t)
    (hformula : ((R + K) * (f K * deriv g K - deriv f K * g K) +
      ∫ t in Ici K, deriv (fun z => (R + z) * (f z * deriv g z - deriv f z * g z)) t) = L) :
    (Real.exp (-q * R) / Real.sqrt R) * |L| ≤
      2 * D * M * (1 + K) * Real.exp (ρ * K) +
        D * C * (1 + K) * (1 / (2 * ρ) + 1 / (2 * ρ) ^ 2) := by
  let w := Real.exp (-q * R) / Real.sqrt R
  let Z : ℝ → ℝ := fun z => (R + z) * (f z * deriv g z - deriv f z * g z)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hbase : w * |Z K| ≤ 2 * D * M * (1 + K) * Real.exp (ρ * K) := by
    have hb₁ := renormalized_growing_product_bound (c := -ρ) hR hK hD hM
      (hmode K le_rfl).2 (by simpa only [sub_eq_add_neg] using hf)
    have hb₂ := renormalized_growing_product_bound (c := -ρ) hR hK hD hM
      (hmode K le_rfl).1 (by simpa only [sub_eq_add_neg] using hdf)
    simp only [neg_neg] at hb₁ hb₂
    have hz : |Z K| ≤ |(R + K) * deriv g K * f K| +
        |(R + K) * g K * deriv f K| := by
      rw [show Z K = (R + K) * deriv g K * f K -
        (R + K) * g K * deriv f K by dsimp [Z]; ring]
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((R + K) * deriv g K * f K) (-((R + K) * g K * deriv f K))
    calc
      w * |Z K| ≤ w * (|(R + K) * deriv g K * f K| +
          |(R + K) * g K * deriv f K|) := mul_le_mul_of_nonneg_left hz hw
      _ = w * |(R + K) * deriv g K * f K| +
          w * |(R + K) * g K * deriv f K| := mul_add _ _ _
      _ ≤ D * M * (1 + K) * Real.exp (ρ * K) +
          D * M * (1 + K) * Real.exp (ρ * K) := add_le_add hb₁ hb₂
      _ = _ := by ring
  have hcont : ContinuousOn (deriv Z) (Ici K) :=
    (((continuous_const.add continuous_id).continuousOn.neg.mul hF).mul hg).congr
      (fun t ht => (hd t ht).deriv)
  have htail := affine_tail_bound_from_zero (show 0 < 2 * ρ by positivity) hK
    (mul_nonneg hD hC) (hcont.const_mul w) (fun t ht => ?_)
  · rw [integral_const_mul, abs_mul, abs_of_nonneg hw] at htail
    change w * |L| ≤ _
    rw [← hformula]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans
      (by rw [mul_add]; exact add_le_add hbase htail)
  · rw [abs_mul, abs_of_nonneg hw, (hd t ht).deriv,
      show -(R + t) * F t * g t = -((R + t) * g t * F t) by ring, abs_neg]
    exact renormalized_growing_product_bound hR (hK.trans ht) hD hC
      (hmode t ht).1 (hforce t ht)

/-- The same positive physical coefficients have a common renormalized bound,
chosen before the coupling, degree, minimizer and any later amplitude set. -/
theorem exists_uniform_normalized_physical_coefficient_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ Cphys : ℝ, 0 < Cphys ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let G : ℝ → ℝ := fun t => (n : ℝ) / (R + t) * U.2 (R + t)
          let H : ℝ → ℝ := fun t => 1 - U.1 (R + t)
          let g1 : ℝ → ℝ := fun t => ModifiedBessel.I 1 (Real.sqrt 2 * (R + t))
          let g0 : ℝ → ℝ := fun t => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * (R + t))
          let Cg : ℝ → ℝ := fun t => (R + t) * (G t * deriv g1 t - deriv G t * g1 t)
          let Ch : ℝ → ℝ := fun t => (R + t) * (H t * deriv g0 t - deriv H t * g0 t)
          ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
            Tendsto Cg atTop (𝓝 ((n : ℝ) * A)) ∧ Tendsto Ch atTop (𝓝 B) ∧
            (∀ Y : ℝ, K ≤ Y →
              (Cg Y + ∫ t in Ici Y, deriv Cg t) = (n : ℝ) * A ∧
              (Ch Y + ∫ t in Ici Y, deriv Ch t) = B) ∧
            (Real.exp (-Real.sqrt 2 * R) / Real.sqrt R) * |(n : ℝ) * A| +
              (Real.exp (-Real.sqrt (2 * (β : ℝ)) * R) / Real.sqrt R) * |B| ≤ Cphys := by
  obtain ⟨Ks, hKs, M, hM, C, hC, Ns, hNs, hsource⟩ :=
    exists_uniform_physical_source_bounds J hJ hJo ρ hρ hgap
  obtain ⟨Kl, hKl, Nl, hNl, hlimits⟩ :=
    exists_uniform_positive_physical_coefficient_limits J hJ hJo ρ hρ hgap
  obtain ⟨Nr, hNr, hRadius⟩ := exists_uniform_magneticRadius_ge (max 1 ρ⁻¹)
    (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨D, hD, hmode⟩ := ModifiedBessel.exists_uniform_normalized_mode_envelopes ρ hρ
  let K := max Ks Kl
  have hK : 1 ≤ K := hKs.trans (le_max_left _ _)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let E := 2 * D * M * (1 + K) * Real.exp (ρ * K) +
    D * C * (1 + K) * (1 / (2 * ρ) + 1 / (2 * ρ) ^ 2)
  refine ⟨K, hK, 2 * E, by dsimp [E]; positivity,
    max Ns (max Nl Nr), hNs.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R G H g1 g0 Cg Ch
  have hns : Ns ≤ n := (le_max_left _ _).trans hn
  have hnl : Nl ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnr : Nr ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := (by decide : 1 ≤ 2).trans (hNs.trans hns)
  obtain ⟨A, hA, B, hB, hTG, hTH, _, _, hformula⟩ := hlimits β hβ n hnl U hU hmin
  have hRb : max 1 ρ⁻¹ ≤ R := hRadius β n hnr U hU hmin
  have hR : 1 ≤ R := (le_max_left _ _).trans hRb
  have hRt (t : ℝ) (ht : t ∈ Ici K) : 0 < R + t :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hR) (hK0.trans ht)
  have hρR : 1 ≤ ρ * R := (inv_le_iff_one_le_mul₀' hρ).mp
    ((le_max_right _ _).trans hRb)
  have hrates := exterior_bessel_rate_margins J hρ hgap β hβ
  have hgrowth (q : Ioi (0 : ℝ)) (hq : ρ ≤ (q : ℝ)) (hq4 : (q : ℝ) ≤ 4)
      (ν : ℕ) (t : ℝ) (ht : t ∈ Ici K) :
      |ModifiedBessel.I ν ((q : ℝ) * (R + t))| ≤
        D * Real.exp ((q : ℝ) * (R + t)) / Real.sqrt (R + t) ∧
      |deriv (fun z => ModifiedBessel.I ν ((q : ℝ) * (R + z))) t| ≤
        D * Real.exp ((q : ℝ) * (R + t)) / Real.sqrt (R + t) := by
    have hdom : 1 ≤ (q : ℝ) * (R + t) :=
      (hρR.trans (mul_le_mul_of_nonneg_right hq (zero_le_one.trans hR))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hK0.trans ht)) q.property.le)
    obtain ⟨_, _, _, _, hI⟩ := hmode q ⟨R + t, hRt t ht⟩ hq hq4 hdom
    refine ⟨(hI ν).1, ?_⟩
    rw [show deriv (fun z => ModifiedBessel.I ν ((q : ℝ) * (R + z))) t =
      deriv (fun z => ModifiedBessel.I ν ((q : ℝ) * z)) (R + t) from
        deriv_comp_const_add (fun z : ℝ => ModifiedBessel.I ν ((q : ℝ) * z)) R t]
    exact (hI ν).2
  let Fg : ℝ → ℝ := fun t => -4 * G t * H t + 2 * G t * H t ^ 2
  let Fh : ℝ → ℝ := fun t =>
    -(G t ^ 2 - G t ^ 2 * H t + 3 * (β : ℝ) * H t ^ 2 - (β : ℝ) * H t ^ 3)
  have unweight (a v T : ℝ) (hb : Real.exp a * |v| ≤ T) :
      |v| ≤ T * Real.exp (-a) := by
    calc
      |v| ≤ T / Real.exp a := (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hb)
      _ = T * Real.exp (-a) := by rw [div_eq_mul_inv, ← Real.exp_neg]
  have hFb (t : ℝ) (ht : t ∈ Ici K) :
      |Fg t| ≤ C * Real.exp (-((Real.sqrt 2 + 2 * ρ) * t)) ∧
      |Fh t| ≤ C * Real.exp (-((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * t)) := by
    have hb := (hsource β hβ n hns U hU hmin).2 t ((le_max_left _ _).trans ht)
    change Real.exp ((Real.sqrt 2 + 2 * ρ) * t) *
        |(n : ℝ) / (R + t) * (-4 * U.2 (R + t) * H t + 2 * U.2 (R + t) * H t ^ 2)| ≤ C ∧
      Real.exp ((Real.sqrt (2 * (β : ℝ)) + 2 * ρ) * t) *
        |-((n : ℝ) ^ 2 / (R + t) ^ 2 * U.2 (R + t) ^ 2) +
          (n : ℝ) ^ 2 / (R + t) ^ 2 * U.2 (R + t) ^ 2 * H t -
          3 * (β : ℝ) * H t ^ 2 + (β : ℝ) * H t ^ 3| ≤ C at hb
    have he := signed_source_normalizations (n : ℝ) (R + t) (U.2 (R + t)) (H t) β
    rw [he.1, he.2] at hb
    exact ⟨unweight _ _ _ hb.1, unweight _ _ _ hb.2⟩
  have hjet (j : ℕ) (hj : j ≤ 2) :=
    (hsource β hβ n hns U hU hmin).1 K (le_max_left _ _) j hj
  have hj0 : Real.exp ((Real.sqrt 2 - ρ) * K) * |G K| ≤ M ∧
      Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * K) * |H K| ≤ M := by
    simpa only [iteratedDeriv_zero, G, H, R, abs_mul, Real.abs_exp] using hjet 0 (by decide)
  have hj1 : Real.exp ((Real.sqrt 2 - ρ) * K) * |deriv G K| ≤ M ∧
      Real.exp ((Real.sqrt (2 * (β : ℝ)) - ρ) * K) * |deriv H K| ≤ M := by
    simpa only [iteratedDeriv_one, abs_mul, Real.abs_exp] using hjet 1 (by decide)
  have hcG : ContinuousOn G (Ici K) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).1.continuousAt.continuousWithinAt
  have hcH : ContinuousOn H (Ici K) := fun t ht =>
    (physical_translated_equations hn1 hU hmin (hRt t ht)).2.1.continuousAt.continuousWithinAt
  have hcFg : ContinuousOn Fg (Ici K) :=
    ((hcG.const_mul (-4)).mul hcH).add ((hcG.const_mul 2).mul (hcH.pow 2))
  have hcFh : ContinuousOn Fh (Ici K) :=
    ((((hcG.pow 2).sub ((hcG.pow 2).mul hcH)).add
      ((hcH.pow 2).const_mul (3 * (β : ℝ)))).sub ((hcH.pow 3).const_mul (β : ℝ))).neg
  have hbG := renormalized_coefficient_bound hR hK0 hρ hD.le hM.le hC.le
    (unweight _ _ _ hj0.1) (unweight _ _ _ hj1.1)
    (ModifiedBessel.normalized_modes_continuousOn exteriorMagneticRate (1 : Fin 2)
      (zero_lt_one.trans_le hR) hK0).2 hcFg
    (hgrowth exteriorMagneticRate hrates.1 hrates.2.1 1)
    (fun t ht => (hFb t ht).1)
    (fun t ht => (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).1)
    (hformula K (le_max_right _ _)).1
  have hbH := renormalized_coefficient_bound hR hK0 hρ hD.le hM.le hC.le
    (unweight _ _ _ hj0.2) (unweight _ _ _ hj1.2)
    (ModifiedBessel.normalized_modes_continuousOn (exteriorScalarRate β) (0 : Fin 2)
      (zero_lt_one.trans_le hR) hK0).2 hcFh
    (hgrowth (exteriorScalarRate β) hrates.2.2.1 hrates.2.2.2.1 0)
    (fun t ht => (hFb t ht).2)
    (fun t ht => (physical_coefficient_derivatives β hn1 hU hmin (hRt t ht)).2)
    (hformula K (le_max_right _ _)).2
  refine ⟨A, hA, B, hB, hTG, hTH,
    fun Y hY => hformula Y ((le_max_right _ _).trans hY), ?_⟩
  exact (add_le_add hbG hbH).trans_eq (by dsimp only [E]; ring)

/-- The inverse renormalization is exactly the admitted magnetic/scalar amplitude map. -/
theorem shifted_coefficient_inverse (q R n : Ioi (0 : ℝ)) (A B : ℝ) :
    ModifiedBessel.magneticCoefficient q R n
      (Real.sqrt (Real.pi / (2 * (q : ℝ))) *
        (Real.exp (-(q : ℝ) * (R : ℝ)) / Real.sqrt R) * ((n : ℝ) * A)) = A ∧
    ModifiedBessel.scalarCoefficient q R
      (Real.sqrt (Real.pi / (2 * (q : ℝ))) *
        (Real.exp (-(q : ℝ) * (R : ℝ)) / Real.sqrt R) * B) = B := by
  have hs : Real.sqrt (2 * (q : ℝ) * (R : ℝ) / Real.pi) *
      Real.sqrt (Real.pi / (2 * (q : ℝ))) = Real.sqrt R := by
    rw [← Real.sqrt_mul (show 0 ≤ 2 * (q : ℝ) * (R : ℝ) / Real.pi from
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) q.property.le) R.property.le) Real.pi_pos.le),
      show (2 * (q : ℝ) * (R : ℝ) / Real.pi) * (Real.pi / (2 * (q : ℝ))) = (R : ℝ) by
        field_simp [Real.pi_ne_zero, q.property.ne']]
  have he : Real.exp ((q : ℝ) * (R : ℝ)) * Real.exp (-(q : ℝ) * (R : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  dsimp only [ModifiedBessel.magneticCoefficient, ModifiedBessel.scalarCoefficient]
  constructor
  · calc
      _ = (Real.sqrt (2 * (q : ℝ) * (R : ℝ) / Real.pi) *
          Real.sqrt (Real.pi / (2 * (q : ℝ)))) *
          (Real.exp ((q : ℝ) * (R : ℝ)) * Real.exp (-(q : ℝ) * (R : ℝ))) *
          ((n : ℝ) * A) / ((n : ℝ) * Real.sqrt R) := by ring
      _ = A := by rw [hs, he]; field_simp [n.property.ne', (Real.sqrt_pos.mpr R.property).ne']
  · calc
      _ = (Real.sqrt (2 * (q : ℝ) * (R : ℝ) / Real.pi) *
          Real.sqrt (Real.pi / (2 * (q : ℝ)))) *
          (Real.exp ((q : ℝ) * (R : ℝ)) * Real.exp (-(q : ℝ) * (R : ℝ))) *
          B / Real.sqrt R := by ring
      _ = B := by rw [hs, he]; field_simp [(Real.sqrt_pos.mpr R.property).ne']

/-- The actual physical hatted amplitudes are uniformly bounded. Their raw
coefficients are literally the two public amplitude maps and retain the same
finite limits and all later cutoff formulas. -/
theorem exists_uniform_physical_amplitudes
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J) (hJo : OrdConnected J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hgap : 4 * ρ < sInf (Set.range (fun β : J =>
      min (Real.sqrt (2 * (β.val : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β.val : ℝ)))))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ Cphys : ℝ, 0 < Cphys ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let hnpos : 0 < n := (by decide : 0 < 2).trans_le (hN.trans hn)
          let R : Ioi (0 : ℝ) := ⟨radialMagneticRadius (hN.trans hn) β.property.1 hU hmin,
            ((radialMagneticRadius_characterization (hN.trans hn) β.property.1 hU hmin _).mpr rfl).1⟩
          let G : ℝ → ℝ := fun t => (n : ℝ) / ((R : ℝ) + t) * U.2 ((R : ℝ) + t)
          let H : ℝ → ℝ := fun t => 1 - U.1 ((R : ℝ) + t)
          let g1 : ℝ → ℝ := fun t => ModifiedBessel.I 1 (Real.sqrt 2 * ((R : ℝ) + t))
          let g0 : ℝ → ℝ := fun t => ModifiedBessel.I 0 (Real.sqrt (2 * (β : ℝ)) * ((R : ℝ) + t))
          let Cg : ℝ → ℝ := fun t => ((R : ℝ) + t) * (G t * deriv g1 t - deriv G t * g1 t)
          let Ch : ℝ → ℝ := fun t => ((R : ℝ) + t) * (H t * deriv g0 t - deriv H t * g0 t)
          ∃ Ahat : ℝ, 0 < Ahat ∧ ∃ Bhat : ℝ, 0 < Bhat ∧
            let A := exteriorMagneticCoefficient n hnpos R Ahat
            let B := exteriorScalarCoefficient β R Bhat
            0 < A ∧ 0 < B ∧ Tendsto Cg atTop (𝓝 ((n : ℝ) * A)) ∧ Tendsto Ch atTop (𝓝 B) ∧
            (∀ Y : ℝ, K ≤ Y →
              (Cg Y + ∫ t in Ici Y, deriv Cg t) = (n : ℝ) * A ∧
              (Ch Y + ∫ t in Ici Y, deriv Ch t) = B) ∧
            |Ahat| + |Bhat| ≤ Cphys := by
  obtain ⟨K, hK, C, hC, N, hN, hdata⟩ :=
    exists_uniform_normalized_physical_coefficient_bound J hJ hJo ρ hρ hgap
  have hS : 0 < Real.sqrt (Real.pi / (2 * ρ)) :=
    Real.sqrt_pos.mpr (div_pos Real.pi_pos (mul_pos (by norm_num) hρ))
  refine ⟨K, hK, Real.sqrt (Real.pi / (2 * ρ)) * C, mul_pos hS hC, N, hN, ?_⟩
  intro β hβ n hn U hU hmin hnpos R G H g1 g0 Cg Ch
  obtain ⟨A, hA, B, hB, hTG, hTH, hformula, hb⟩ := hdata β hβ n hn U hU hmin
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hm : 0 < (exteriorMagneticRate : ℝ) := exteriorMagneticRate.property
  have hμ : 0 < (exteriorScalarRate β : ℝ) := (exteriorScalarRate β).property
  let wm := Real.exp (-(exteriorMagneticRate : ℝ) * (R : ℝ)) / Real.sqrt R
  let wh := Real.exp (-(exteriorScalarRate β : ℝ) * (R : ℝ)) / Real.sqrt R
  have hwm : 0 < wm := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr R.property)
  have hwh : 0 < wh := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr R.property)
  let a := Real.sqrt (Real.pi / (2 * (exteriorMagneticRate : ℝ))) * wm * ((n : ℝ) * A)
  let b := Real.sqrt (Real.pi / (2 * (exteriorScalarRate β : ℝ))) * wh * B
  have ha : 0 < a := mul_pos (mul_pos
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos (mul_pos (by norm_num) hm))) hwm) (mul_pos hnR hA)
  have hbpos : 0 < b := mul_pos (mul_pos
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos (mul_pos (by norm_num) hμ))) hwh) hB
  have heA : exteriorMagneticCoefficient n hnpos R a = A := by
    simpa only [exteriorMagneticCoefficient, a, wm] using
      (shifted_coefficient_inverse exteriorMagneticRate R ⟨(n : ℝ), hnR⟩ A B).1
  have heB : exteriorScalarCoefficient β R b = B := by
    simpa only [exteriorScalarCoefficient, b, wh] using
      (shifted_coefficient_inverse (exteriorScalarRate β) R ⟨(n : ℝ), hnR⟩ A B).2
  have pref (q : ℝ) (hq : ρ ≤ q) :
      Real.sqrt (Real.pi / (2 * q)) ≤ Real.sqrt (Real.pi / (2 * ρ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le
      (mul_pos (by norm_num) hρ) (mul_le_mul_of_nonneg_left hq (by norm_num)))
  have hrates := exterior_bessel_rate_margins J hρ hgap β hβ
  have hhat : |a| + |b| ≤ Real.sqrt (Real.pi / (2 * ρ)) * C := by
    calc
      |a| + |b| = Real.sqrt (Real.pi / (2 * (exteriorMagneticRate : ℝ))) * (wm * |(n : ℝ) * A|) +
          Real.sqrt (Real.pi / (2 * (exteriorScalarRate β : ℝ))) * (wh * |B|) := by
        rw [abs_of_pos ha, abs_of_pos hbpos, abs_of_pos (mul_pos hnR hA), abs_of_pos hB]
        dsimp only [a, b]
        ring
      _ ≤ Real.sqrt (Real.pi / (2 * ρ)) * (wm * |(n : ℝ) * A|) +
          Real.sqrt (Real.pi / (2 * ρ)) * (wh * |B|) :=
        add_le_add (mul_le_mul_of_nonneg_right (pref _ hrates.1) (mul_nonneg hwm.le (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right (pref _ hrates.2.2.1) (mul_nonneg hwh.le (abs_nonneg _)))
      _ = Real.sqrt (Real.pi / (2 * ρ)) * (wm * |(n : ℝ) * A| + wh * |B|) := by ring
      _ ≤ Real.sqrt (Real.pi / (2 * ρ)) * C := mul_le_mul_of_nonneg_left hb hS.le
  refine ⟨a, ha, b, hbpos, ?_⟩
  dsimp only
  rw [heA, heB]
  exact ⟨hA, hB, hTG, hTH, hformula, hhat⟩

end GiantVortex.RadialExterior
end
