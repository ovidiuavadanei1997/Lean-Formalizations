module

public import GiantVortex.HalfLineGaussianWeightPositivity
public import GiantVortex.HalfLineWeightedJetConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An absolute Gaussian envelope gives small normalized half-line jets.
The cutoff factor is retained explicitly, including the polynomial radius. -/

noncomputable section
public section
open Set
namespace GiantVortex.HalfLineGaussian

theorem exp_le_normalized_weight {K c d p : ℝ}
    (hK : 0 ≤ K) (hcd : c ≤ d) (hp : 0 ≤ p) (x : Ici K) :
    Real.exp (-d*(x:ℝ)^2) ≤
      (Real.exp (-d*K^2)*(1+K)^(-p))*
        weight (by linarith only [hK] : -1 < K) c p x := by
  have hbase : 0 < 1+K := by linarith only [hK]
  have hx : 0 ≤ (x:ℝ) := hK.trans x.property
  have hpoly : 1 ≤ (1+K)^(-p)*(1+(x:ℝ))^p := by
    rw [Real.rpow_neg hbase.le, inv_mul_eq_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hbase p)).mpr
      (by
        simpa only [one_mul] using
          Real.rpow_le_rpow hbase.le (by linarith only [show K ≤ (x:ℝ) from x.property]) hp)
  have hsq : 0 ≤ (x:ℝ)^2-K^2 := sub_nonneg.mpr ((sq_le_sq₀ hK hx).mpr x.property)
  have he : Real.exp (-d*(x:ℝ)^2) ≤
      Real.exp (-d*K^2)*Real.exp (-c*((x:ℝ)^2-K^2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcd) hsq]
  calc
    Real.exp (-d*(x:ℝ)^2) ≤ Real.exp (-d*K^2)*Real.exp (-c*((x:ℝ)^2-K^2)) := he
    _ ≤ (Real.exp (-d*K^2)*Real.exp (-c*((x:ℝ)^2-K^2)))*
        ((1+K)^(-p)*(1+(x:ℝ))^p) := by
      exact le_mul_of_one_le_right (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le hpoly
    _ = _ := by unfold weight; dsimp only [ContinuousMap.coe_mk]; ring

theorem exists_jet_of_gaussian_envelope {K c d p A : ℝ} {u v : ℝ → ℝ}
    (hK : 0 ≤ K) (hcd : c ≤ d) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hu : ∀ x ∈ Ici K, HasDerivWithinAt u (v x) (Ici K) x)
    (hv : ContinuousOn v (Ici K))
    (hb : ∀ x ∈ Ici K, |u x| ≤ A*Real.exp (-d*x^2) ∧
      |v x| ≤ A*Real.exp (-d*x^2)) :
    let ha : -1 < K := by linarith only [hK]
    ∃ z : HalfLineC1.Jet K (weight ha c p) (derivativeWeight ha c p),
      (∀ x, HalfLineC1.value z x = u x ∧ HalfLineC1.velocity z x = v x) ∧
      ‖z‖ ≤ (2*A*Real.exp (-d*K^2))*(1+K)^(-p) := by
  intro ha
  let B := (A*Real.exp (-d*K^2))*(1+K)^(-p)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le)
    (Real.rpow_nonneg (by linarith only [hK]) _)
  have he (x : Ici K) : A*Real.exp (-d*(x:ℝ)^2) ≤ B*weight ha c p x := by
    exact (mul_le_mul_of_nonneg_left (exp_le_normalized_weight hK hcd hp x) hA).trans_eq
      (by dsimp only [B]; ring)
  obtain ⟨z,hz,hn⟩ := HalfLineC1.exists_jet_of_bounds (weight_pos ha c p)
    (derivativeWeight_pos ha c p) hB hB hu hv
    (fun x => (hb x x.property).1.trans (he x))
    (fun x => ((hb x x.property).2.trans (he x)).trans
      (mul_le_mul_of_nonneg_left
        (show weight ha c p x ≤ derivativeWeight ha c p x from
          le_mul_of_one_le_left (weight_pos ha c p x).le
            (by linarith only [hK,show K ≤ (x:ℝ) from x.property])) hB))
  exact ⟨z,hz,hn.trans_eq (by dsimp only [B]; ring)⟩

end GiantVortex.HalfLineGaussian
end
