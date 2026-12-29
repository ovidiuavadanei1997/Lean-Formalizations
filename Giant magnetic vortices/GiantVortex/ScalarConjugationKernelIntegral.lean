module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Exact integral transformations for multiplication of the scalar Green kernel. -/

public section
open Set MeasureTheory
namespace GiantVortex.ScalarConjugationKernelIntegral

theorem multiply_source {K T a : ℝ} (hKT : K ≤ T) {b G F Fb : ℝ → ℝ}
    (hFb : ∀ s ∈ Icc K T, Fb s = b s * F s)
    (hInt : IntervalIntegrable (fun s => G s * Fb s) volume K T) :
    IntervalIntegrable (fun s => (a * b s * G s) * F s) volume K T ∧
    (∫ s in K..T, (a * b s * G s) * F s) = a * (∫ s in K..T, G s * Fb s) :=
  have heq : ∀ s ∈ Icc K T, a * (G s * Fb s) = (a * b s * G s) * F s :=
    fun s hs => (congrArg (fun y => a * (G s * y)) (hFb s hs)).trans (by ring)
  ⟨(hInt.const_mul a).congr_uIoo (fun s hs => heq s (Ioo_subset_Icc_self ((uIoo_of_le hKT) ▸ hs))),
    (intervalIntegral.integral_congr (fun s hs => (heq s ((uIcc_of_le hKT) ▸ hs)).symm)).trans
      (intervalIntegral.integral_const_mul a (fun s => G s * Fb s))⟩

theorem differentiated_multiply_source {K T a ap w : ℝ} (hKT : K ≤ T)
    {b G H F Fb : ℝ → ℝ} (hFb : ∀ s ∈ Icc K T, Fb s = b s * F s)
    (hG : IntervalIntegrable (fun s => G s * Fb s) volume K T)
    (hH : IntervalIntegrable (fun s => H s * Fb s) volume K T) :
    IntervalIntegrable (fun s => ((ap*b s*G s+a*b s*H s)/w)*F s) volume K T ∧
    (∫ s in K..T, ((ap*b s*G s+a*b s*H s)/w)*F s) =
      (ap*(∫ s in K..T, G s*Fb s)+a*(∫ s in K..T, H s*Fb s))/w :=
  have hGI := multiply_source (a := ap) hKT hFb hG
  have hHI := multiply_source (a := a) hKT hFb hH
  have heq : (fun s => ((ap*b s*G s+a*b s*H s)/w)*F s) =
      (fun s => ((ap*b s*G s)*F s+(a*b s*H s)*F s)/w) := by funext s; ring
  ⟨heq ▸ ((hGI.1.add hHI.1).div_const w), by
    rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add hGI.1 hHI.1, hGI.2, hHI.2]⟩

theorem subtract_source {K T : ℝ} {G H F : ℝ → ℝ}
    (hG : IntervalIntegrable (fun s => G s * F s) volume K T)
    (hH : IntervalIntegrable (fun s => H s * F s) volume K T) :
    IntervalIntegrable (fun s => (G s-H s)*F s) volume K T ∧
    (∫ s in K..T, (G s-H s)*F s) = (∫ s in K..T, G s*F s)-(∫ s in K..T, H s*F s) :=
  have heq : (fun s => (G s-H s)*F s) = (fun s => G s*F s-H s*F s) := by funext s; ring
  ⟨heq ▸ hG.sub hH, by rw [heq, intervalIntegral.integral_sub hG hH]⟩

theorem divide_source {K T w : ℝ} {G F : ℝ → ℝ}
    (hG : IntervalIntegrable (fun s => G s*F s) volume K T) :
    IntervalIntegrable (fun s => (G s/w)*F s) volume K T ∧
    (∫ s in K..T, (G s/w)*F s) = (∫ s in K..T, G s*F s)/w :=
  have heq : (fun s => (G s/w)*F s) = (fun s => (G s*F s)/w) := by funext s; ring
  ⟨heq ▸ hG.div_const w, by rw [heq, intervalIntegral.integral_div]⟩

end GiantVortex.ScalarConjugationKernelIntegral
end
