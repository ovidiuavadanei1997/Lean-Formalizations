module

public import GiantVortex.RightTailData
import GiantVortex.PlanarTailGreenJets
import GiantVortex.ExteriorBesselGreenJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The planar and translated radial Green integrals on a closed right ray.
The same constant bounds all three weighted jets for either kernel. -/

public section
open Set MeasureTheory
namespace GiantVortex.RightTail

private theorem planar_weight_bound {ρ q K x A b v : ℝ} (hρ : 0 < ρ) (hq : 0 < q)
    (hx : K ≤ x) (hA : 0 ≤ A) (hb : b ≤ 64)
    (hv : |v| ≤ A * b * Real.exp (-(q + ρ) * x) / ((q + ρ) ^ 2 - q ^ 2)) :
    Real.exp (q * x) * |v| ≤ 64 / ρ ^ 2 * A * Real.exp (-ρ * K) :=
  calc
    _ ≤ Real.exp (q * x) * (A * b * Real.exp (-(q + ρ) * x) / ((q + ρ) ^ 2 - q ^ 2)) :=
      mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ = A * b * Real.exp (-ρ * x) / ((q + ρ) ^ 2 - q ^ 2) := by
      rw [← mul_div_assoc, mul_left_comm, ← Real.exp_add,
        show q * x + -(q + ρ) * x = -ρ * x by ring]
    _ ≤ A * 64 * Real.exp (-ρ * K) / ρ ^ 2 :=
      div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hb hA)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hρ.le)))
          (Real.exp_pos _).le (by positivity))
        (sq_pos_of_pos hρ) (by linarith only [mul_pos hq hρ])
    _ = _ := by ring

/-- A forcing term with an extra decay rate ρ gives a closed-ray C² response
whose weighted jets gain the factor exp (-ρ K), uniformly in the cutoff,
the rate, the order and the radial translation. -/
theorem exists_green_jets (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Option ℝ) (q K A : ℝ),
      ρ ≤ q → q ≤ 4 → 1 ≤ K → large r q → 0 ≤ A → ∀ ν : Fin 2, ∀ F : ℝ → ℝ,
      ContinuousOn F (Ici K) →
      (∀ t ∈ Ici K, |F t| ≤ A * Real.exp (-(q + ρ) * t)) →
      ∃ V : Fin 3 → ℝ → ℝ,
        (∀ j, ContinuousOn (V j) (Ici K)) ∧
        (∀ (j : Fin 2) x, x ∈ Ici K → HasDerivWithinAt (V j.castSucc) (V j.succ x) (Ici K) x) ∧
        (∀ j x, x ∈ Ici K → Real.exp (q * x) * |V j x| ≤ C * A * Real.exp (-ρ * K)) ∧
        (∀ x ∈ Ici K, IntegrableOn (fun t => kernel r q ν x t * F t) (Ici x) ∧
          V 0 x = ∫ t in Ici x, kernel r q ν x t * F t) := by
  obtain ⟨B, hB, hrad⟩ := ModifiedBessel.exists_uniform_green_jet_family ρ hρ
  refine ⟨max B (64 / ρ ^ 2), hB.trans_le (le_max_left _ _),
    fun r q K A hq hq4 hK hr hA ν F hF hFb => ?_⟩
  exact
    have hq₀ := hρ.trans_le hq
    have hle {D : ℝ} (hD : D ≤ max B (64 / ρ ^ 2)) :
        D * A * Real.exp (-ρ * K) ≤ max B (64 / ρ ^ 2) * A * Real.exp (-ρ * K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hA) (Real.exp_pos _).le
    match r with
    | some R =>
      have hR := (hr R rfl).1
      have hqR : 1 ≤ q * R := (by norm_num : (1 : ℝ) ≤ 8).trans (hr R rfl).2
      have hK₀ := zero_le_one.trans hK
      have hi := ModifiedBessel.normalized_green_response_integral ⟨q, hq₀⟩ ν hR hK₀ hqR
        hρ hA hF hFb
      let ⟨V, hc, hd, hb, hv, _⟩ := hrad ⟨q, hq₀⟩ hq hq4 R K A hR hK₀ hqR hA ν F hF hFb
      ⟨V, hc, hd, fun j x hx => (hb j x hx).trans (hle (le_max_left _ _)),
        fun x hx => ⟨(hi x hx).1, hv x hx⟩⟩
    | none =>
      let w := fun x => ∫ t in Ici x, Real.sinh (q * (t - x)) / q * F t
      let v := fun x => ∫ t in Ici x, -Real.cosh (q * (t - x)) * F t
      let u := fun x => q ^ 2 * w x + F x
      let V : Fin 3 → ℝ → ℝ := ![w, v, u]
      have hd := ForwardTailGreen.planar_response_jets hq₀ hρ hA hF hFb
      have hw : ContinuousOn w (Ici K) := fun x hx => (hd x hx).2.2.1.continuousWithinAt
      have hc : ∀ j, ContinuousOn (V j) (Ici K)
        | 0 => hw
        | 1 => fun x hx => (hd x hx).2.2.2.continuousWithinAt
        | 2 => show ContinuousOn u (Ici K) from (continuousOn_const.mul hw).add hF
      have hdV : ∀ (j : Fin 2) x, x ∈ Ici K →
          HasDerivWithinAt (V j.castSucc) (V j.succ x) (Ici K) x
        | 0, x, hx => (hd x hx).2.2.1
        | 1, x, hx => (hd x hx).2.2.2
      have hp : q + ρ ≤ 8 := by linarith only [hq, hq4]
      have hp₂ : (q + ρ) ^ 2 ≤ 64 :=
        (pow_le_pow_left₀ (add_nonneg hq₀.le hρ.le) hp 2).trans (by norm_num)
      have hb := RightGreenResponse.right_response_bounds hq₀ (lt_add_of_pos_right q hρ)
        hA hF hFb
      have hbV : ∀ j x, x ∈ Ici K →
          Real.exp (q * x) * |V j x| ≤ 64 / ρ ^ 2 * A * Real.exp (-ρ * K)
        | 0, x, hx => planar_weight_bound hρ hq₀ hx hA (by norm_num : (1 : ℝ) ≤ 64)
            (show |w x| ≤ _ by simpa only [mul_one] using (hb x hx).2.2.1)
        | 1, x, hx => planar_weight_bound hρ hq₀ hx hA (hp.trans (by norm_num))
            (show |v x| ≤ _ by simpa only [v, neg_mul, integral_neg] using (hb x hx).2.2.2.1)
        | 2, x, hx => planar_weight_bound hρ hq₀ hx hA hp₂ (hb x hx).2.2.2.2
      ⟨V, hc, hdV, fun j x hx => (hbV j x hx).trans (hle (le_max_right _ _)),
        fun x hx => ⟨(hd x hx).1, rfl⟩⟩

end GiantVortex.RightTail
end
