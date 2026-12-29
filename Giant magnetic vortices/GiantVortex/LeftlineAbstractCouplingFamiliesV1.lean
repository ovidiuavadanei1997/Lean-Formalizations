module

public import GiantVortex.LeftlineAbstractCouplingValuesV1
public import GiantVortex.LeftlineCouplingEtaGaussianEnvelopesV1
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Literal coupling families over abstract positive profiles. The source
wrapper supplies the reference comparisons; this construction selects no
physical profile and derives the common Gaussian envelopes and output tail. -/

public section

open Set Real

namespace GiantVortex.AbstractCouplingCoefficients

open PrivateGaussianMoments

/-- Literal continuous coupling coefficients, their exact identities and a
single positive damping rate and Gaussian constant before every parameter.
The natural pointwise comparisons produce the bounds and the uniform tail. -/
theorem exists_literal_coupling_families
    {A : Type*} [TopologicalSpace A] {Y klo L Uh Up Cr : ℝ}
    (hY : 1 ≤ Y) (hklo : 0 < klo) (hL : 0 < L)
    (hUh : 0 ≤ Uh) (hUp : 0 ≤ Up) (hCr : 0 ≤ Cr)
    (k : A → ℝ) (hk : ∀ a, k a ∈ Icc klo 2)
    (D h0 p r : A → C(Iic (-Y), ℝ))
    (hDj : Continuous (fun z : A × Iic (-Y) => D z.1 z.2))
    (hhj : Continuous (fun z : A × Iic (-Y) => h0 z.1 z.2))
    (hpj : Continuous (fun z : A × Iic (-Y) => p z.1 z.2))
    (hrj : Continuous (fun z : A × Iic (-Y) => r z.1 z.2))
    (hhpos : ∀ a y, 0 < h0 a y) (hppos : ∀ a y, 0 < p a y)
    (hrnonneg : ∀ a y, 0 ≤ r a y)
    (hDlower : ∀ a (y : Iic (-Y)), L * density ((k a - 1) / 2) (k a / 2) (-y) ≤ D a y)
    (hhupper : ∀ a y, h0 a y ≤ Uh * density (k a) (k a) (-y))
    (hpupper : ∀ a y, p a y ≤ Up * density (k a - 2) (k a) (-y))
    (hrbound : ∀ a y, r a y ≤ (Cr / |(y : ℝ)|) * h0 a y) :
    ∃ c dc q σ : A → C(Iic (-Y), ℝ),
      Continuous (fun z : A × Iic (-Y) => c z.1 z.2) ∧
      Continuous (fun z : A × Iic (-Y) => dc z.1 z.2) ∧
      Continuous (fun z : A × Iic (-Y) => q z.1 z.2) ∧
      Continuous (fun z : A × Iic (-Y) => σ z.1 z.2) ∧
      (∀ a y, c a y = h0 a y / (2 * D a y) ∧ dc a y = h0 a y / D a y ∧
        q a y = c a y * p a y / D a y ∧ σ a y = r a y * p a y / h0 a y) ∧
      (∀ a y, 0 < c a y ∧ 0 < dc a y ∧ 0 < q a y ∧ 0 ≤ σ a y ∧
        q a y * D a y = c a y * p a y ∧ dc a y * D a y = h0 a y ∧
        2 * c a y * D a y = h0 a y ∧
        |D a y * c a y * p a y| ≤ (Uh * Up / 2) *
          density (4 * ((k a - 1) / 2)) (2 * k a) (-y) ∧
        σ a y ≤ (Cr * Up) * density (k a - 3) (k a) (-y)) ∧
      ∃ δ Q : ℝ, δ = klo / 4 ∧ 0 < δ ∧ 0 < Q ∧
        (∀ a y, |q a y| ≤ Q * exp (-(2 * δ) * (y : ℝ) ^ 2)) ∧
        (∀ a y, |σ a y * exp (δ * (y : ℝ) ^ 2)| ≤
          (Cr * Up) * exp (-δ * (y : ℝ) ^ 2)) ∧
        Continuous (fun z : A × Iic (-Y) => σ z.1 z.2 * exp (δ * (z.2 : ℝ) ^ 2)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ a (y : Iic (-Y)), M ≤ -(y : ℝ) →
          |σ a y * exp (δ * (y : ℝ) ^ 2)| ≤ ε) := by
  have hyone (y : Iic (-Y)) : 1 ≤ -(y : ℝ) := by
    have hy : (y : ℝ) ≤ -Y := y.property
    linarith only [hy, hY]
  have hypos (y : Iic (-Y)) : 0 < -(y : ℝ) := zero_lt_one.trans_le (hyone y)
  have hyabs (y : Iic (-Y)) : |(y : ℝ)| = -(y : ℝ) :=
    abs_of_nonpos (by have h := hyone y; linarith only [h])
  have hDpos (a : A) (y : Iic (-Y)) : 0 < D a y :=
    (mul_pos hL (density_pos _ _ (hypos y))).trans_le (hDlower a y)
  let c : A → C(Iic (-Y), ℝ) := fun a =>
    ⟨fun y => h0 a y / (2 * D a y),
      (h0 a).continuous.div (continuous_const.mul (D a).continuous)
        (fun y => (mul_pos (by norm_num) (hDpos a y)).ne')⟩
  let dc : A → C(Iic (-Y), ℝ) := fun a =>
    ⟨fun y => h0 a y / D a y,
      (h0 a).continuous.div (D a).continuous (fun y => (hDpos a y).ne')⟩
  let q : A → C(Iic (-Y), ℝ) := fun a =>
    ⟨fun y => c a y * p a y / D a y,
      ((c a).continuous.mul (p a).continuous).div (D a).continuous
        (fun y => (hDpos a y).ne')⟩
  let σ : A → C(Iic (-Y), ℝ) := fun a =>
    ⟨fun y => r a y * p a y / h0 a y,
      ((r a).continuous.mul (p a).continuous).div (h0 a).continuous
        (fun y => (hhpos a y).ne')⟩
  have hcj : Continuous (fun z : A × Iic (-Y) => c z.1 z.2) :=
    hhj.div (continuous_const.mul hDj) (fun z => (mul_pos (by norm_num) (hDpos z.1 z.2)).ne')
  have hdcj : Continuous (fun z : A × Iic (-Y) => dc z.1 z.2) :=
    hhj.div hDj (fun z => (hDpos z.1 z.2).ne')
  have hqj : Continuous (fun z : A × Iic (-Y) => q z.1 z.2) :=
    (hcj.mul hpj).div hDj (fun z => (hDpos z.1 z.2).ne')
  have hσj : Continuous (fun z : A × Iic (-Y) => σ z.1 z.2) :=
    (hrj.mul hpj).div hhj (fun z => (hhpos z.1 z.2).ne')
  have hvals (a : A) (y : Iic (-Y)) :
      0 < c a y ∧ 0 < dc a y ∧ 0 < q a y ∧ 0 ≤ σ a y ∧
        q a y * D a y = c a y * p a y ∧ dc a y * D a y = h0 a y ∧
        2 * c a y * D a y = h0 a y ∧
        |D a y * c a y * p a y| ≤ (Uh * Up / 2) *
          density (4 * ((k a - 1) / 2)) (2 * k a) (-y) ∧
        σ a y ≤ (Cr * Up) * density (k a - 3) (k a) (-y) := by
    have hrb : r a y ≤ (Cr / -(y : ℝ)) * h0 a y := by
      simpa only [hyabs y] using hrbound a y
    exact coupling_values_and_density_bounds (hypos y) (hDpos a y) (hhpos a y)
      (hppos a y) (hrnonneg a y) hCr (hhupper a y) (hpupper a y) hrb
  have hforce (a : A) (y : Iic (-Y)) : |D a y * c a y * p a y| ≤
      (Uh * Up / 2) * density (4 * ((k a - 1) / 2)) (2 * k a) (-y) := (hvals a y).2.2.2.2.2.2.2.1
  have hsigma (a : A) (y : Iic (-Y)) : |σ a y| ≤
      (Cr * Up) * density (k a - 3) (k a) (-y) := by
    rw [abs_of_nonneg (hvals a y).2.2.2.1]
    exact (hvals a y).2.2.2.2.2.2.2.2
  obtain ⟨δ, Q, hδeq, hδ, hQ, hqbound, hσbound, htail⟩ :=
    CouplingEtaGaussianEnvelopes.exists_common_eta_gaussian_envelopes (F := Uh * Up / 2) (B := Cr * Up) hklo hL
      (div_nonneg (mul_nonneg hUh hUp) (by norm_num)) (mul_nonneg hCr hUp)
  refine ⟨c, dc, q, σ, hcj, hdcj, hqj, hσj, ?_, hvals,
    δ, Q, hδeq, hδ, hQ, ?_, ?_, ?_, ?_⟩
  · intro a y
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro a y
    have hb := hqbound (k a) (hk a) (-(y : ℝ)) (hyone y) (D a y) (c a y) (p a y)
      (hDlower a y) (hforce a y)
    simpa only [q, ContinuousMap.coe_mk, neg_sq] using hb
  · intro a y
    have hb := hσbound (k a) (hk a) (-(y : ℝ)) (hyone y) (σ a y) (hsigma a y)
    simpa only [neg_sq] using hb
  · exact hσj.mul ((continuous_const.mul ((continuous_subtype_val.comp continuous_snd).pow 2)).rexp)
  · intro ε hε
    obtain ⟨M, hM, htailM⟩ := htail ε hε
    refine ⟨M, hM, ?_⟩
    intro a y hy
    have hb := htailM (k a) (hk a) (-(y : ℝ)) hy (σ a y) (hsigma a y)
    simpa only [neg_sq] using hb

end GiantVortex.AbstractCouplingCoefficients

end
