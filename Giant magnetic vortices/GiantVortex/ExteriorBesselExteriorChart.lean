module
public import GiantVortex.ExteriorBesselVolterraContraction
public import GiantVortex.ExteriorBesselVolterraCoefficients

/-! The same global Volterra map has classical fixed points with its exact
prescribed raw coefficient limits, uniformly on the same bounded amplitude set. -/

public section
open Set
open scoped NNReal
namespace GiantVortex

/-- A bounded amplitude set and the fixed physical amplitude bound fit one
common scalar bound, chosen before the coupling, degree, minimizer and cutoff. -/
theorem exists_common_amplitude_bound (Cphys : ℝ) (hCphys : 0 < Cphys)
    (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) :
    ∃ M : ℝ, 0 < M ∧ ∀ Ahat Bhat : ℝ,
      ((Ahat, Bhat) ∈ S ∨ |Ahat| + |Bhat| ≤ Cphys) → |Ahat| + |Bhat| ≤ M := by
  obtain ⟨C, hC⟩ := hS.exists_norm_le
  refine ⟨max Cphys (2 * C), hCphys.trans_le (le_max_left _ _), ?_⟩
  intro Ahat Bhat hAB
  rcases hAB with hSAB | hphys
  · have hb := hC (Ahat, Bhat) hSAB
    have hA : |Ahat| ≤ C := by
      simpa only [Real.norm_eq_abs] using (norm_fst_le (Ahat, Bhat)).trans hb
    have hB : |Bhat| ≤ C := by
      simpa only [Real.norm_eq_abs] using (norm_snd_le (Ahat, Bhat)).trans hb
    exact (by linarith only [hA, hB] : |Ahat| + |Bhat| ≤ 2 * C).trans (le_max_right _ _)
  · exact hphys.trans (le_max_left _ _)

/-- The actual uniform contraction constructs exterior solutions with their
prescribed raw coefficients in the common ball. -/
theorem exists_uniform_contractive_exterior_chart (ρ M : ℝ)
    (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∃ Y₀ : Ioi (0 : ℝ), ∃ r : ℝ, 0 < r ∧
      ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ), (Y₀ : ℝ) ≤ (Y : ℝ) →
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n,
      ∃ T : ℝ → ℝ → ExteriorC2Space β Y → ExteriorC2Space β Y,
        (∀ Ahat Bhat z, ExteriorVolterraRelation n hn R
          (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat)
          z (T Ahat Bhat z)) ∧
        ∀ Ahat Bhat, |Ahat| + |Bhat| ≤ M →
          MapsTo (T Ahat Bhat) (Metric.closedBall 0 r) (Metric.closedBall 0 r) ∧
          LipschitzOnWith (1 / 3 : ℝ≥0) (T Ahat Bhat) (Metric.closedBall 0 r) ∧
          ∃ z : ExteriorC2Space β Y,
            z ∈ Metric.closedBall 0 r ∧ T Ahat Bhat z = z ∧ ExteriorEquations R z ∧
            ExteriorBesselCoefficients n hn R
              (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat) z := by
  obtain ⟨Y₀, r, hr, hdata⟩ := exists_uniform_contractive_volterra_operator ρ M hρ hM
  refine ⟨Y₀, r, hr, ?_⟩
  intro β R Y hY hgap hR hmR hμR n hn
  obtain ⟨T, hT, hball⟩ := hdata β R Y hY hgap hR hmR hμR n hn
  refine ⟨T, hT, ?_⟩
  intro Ahat Bhat hAB
  obtain ⟨hmap, hlip, z, hzb, hfixed, heq, _⟩ := hball Ahat Bhat hAB
  refine ⟨hmap, hlip, z, hzb, hfixed, heq, ?_⟩
  have hrel := hT Ahat Bhat z
  rw [hfixed] at hrel
  exact exteriorVolterraRelation_coefficients hρ β R Y hgap hR hmR hμR n hn
    (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat) z z hrel

open Filter
open scoped Topology

/-- Enlarge the common ball to contain a prescribed norm bound D. Moving the
cutoff farther out keeps the same contraction factor. The old fixed point
controls the distance of each image to the origin on the enlarged ball. -/
theorem exists_uniform_contractive_exterior_chart_containing (ρ M D : ℝ)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hD : 0 < D) :
    ∃ Y₀ : Ioi (0 : ℝ), ∃ r : ℝ, D ≤ r ∧
      ∀ β : Ioo (0 : ℝ) 4, ∀ R Y : Ioi (0 : ℝ), (Y₀ : ℝ) ≤ (Y : ℝ) →
      4 * ρ < min (Real.sqrt (2 * (β : ℝ)))
        (2 * Real.sqrt 2 - Real.sqrt (2 * (β : ℝ))) →
      1 ≤ (R : ℝ) → 1 ≤ Real.sqrt 2 * (R : ℝ) →
      1 ≤ Real.sqrt (2 * (β : ℝ)) * (R : ℝ) →
      ∀ n : ℕ, ∀ hn : 0 < n,
      ∃ T : ℝ → ℝ → ExteriorC2Space β Y → ExteriorC2Space β Y,
        (∀ Ahat Bhat z, ExteriorVolterraRelation n hn R
          (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat)
          z (T Ahat Bhat z)) ∧
        ∀ Ahat Bhat, |Ahat| + |Bhat| ≤ M →
          MapsTo (T Ahat Bhat) (Metric.closedBall 0 r) (Metric.closedBall 0 r) ∧
          LipschitzOnWith (1 / 3 : ℝ≥0) (T Ahat Bhat) (Metric.closedBall 0 r) ∧
          ∃ z : ExteriorC2Space β Y,
            z ∈ Metric.closedBall 0 r ∧ T Ahat Bhat z = z ∧ ExteriorEquations R z ∧
            ExteriorBesselCoefficients n hn R
              (exteriorMagneticCoefficient n hn R Ahat) (exteriorScalarCoefficient β R Bhat) z ∧
            ∀ w : ExteriorC2Space β Y, w ∈ Metric.closedBall 0 r → T Ahat Bhat w = w → w = z := by
  obtain ⟨Y₁, r, hr, hchart⟩ := exists_uniform_contractive_exterior_chart ρ M hρ hM
  obtain ⟨C, _, hdiff⟩ := exists_uniform_volterra_difference_bound ρ hρ
  let d := 2 * r + D
  have hdr : r ≤ d := by dsimp only [d]; linarith only [hr, hD]
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos (by norm_num) hρ)))
  have ht : Tendsto (fun t : ℝ => C * (34 * d + 21 * d ^ 2) *
      Real.exp (-(3 * ρ) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul (C * (34 * d + 21 * d ^ 2))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  refine ⟨⟨max (Y₁ : ℝ) K, Y₁.property.trans_le (le_max_left _ _)⟩, d,
    le_add_of_nonneg_left (mul_nonneg (by norm_num) hr.le), ?_⟩
  intro β R Y hY hgap hR hmR hμR n hn
  obtain ⟨T, hT, hball⟩ := hchart β R Y ((le_max_left _ _).trans hY) hgap hR hmR hμR n hn
  refine ⟨T, hT, ?_⟩
  intro a b hab
  obtain ⟨_, _, z, hz, hfixed, heq, hcoeff⟩ := hball a b hab
  have hzn : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hzd : z ∈ Metric.closedBall 0 d := mem_closedBall_zero_iff.mpr (hzn.trans hdr)
  have hsmall : C * (34 * d + 21 * d ^ 2) * Real.exp (-(3 * ρ) * (Y : ℝ)) ≤ 1 / 3 :=
    (hK Y ((le_max_right _ _).trans hY)).le
  have hdist (x : ExteriorC2Space β Y) (hx : x ∈ Metric.closedBall 0 d)
      (w : ExteriorC2Space β Y) (hw : w ∈ Metric.closedBall 0 d) :
      dist (T a b x) (T a b w) ≤ (1 / 3 : ℝ) * dist x w := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hdiff β R Y hgap hR hmR hμR n hn d _ _ x w _ _ hx hw (hT a b x) (hT a b w)).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  refine ⟨?_, ?_, z, hzd, hfixed, heq, hcoeff, ?_⟩
  · intro x hx
    have hu := hdist x hx z hzd
    rw [hfixed] at hu
    change dist (T a b x) 0 ≤ d
    have hx0 : dist x 0 ≤ d := hx
    have hz0 : dist z 0 ≤ r := hz
    have hv := dist_triangle x 0 z
    rw [dist_comm (0 : ExteriorC2Space β Y) z] at hv
    have hd : d = 2 * r + D := rfl
    linarith only [hu, hx0, hz0, hv, dist_triangle (T a b x) z 0, hd, hD]
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx w hw
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hdist x hx w hw
  · intro w hw hfix
    have hu := hdist w hw z hzd
    rw [hfixed, hfix] at hu
    exact dist_eq_zero.mp (by linarith only [hu, dist_nonneg (x := w) (y := z)])

end GiantVortex
end
