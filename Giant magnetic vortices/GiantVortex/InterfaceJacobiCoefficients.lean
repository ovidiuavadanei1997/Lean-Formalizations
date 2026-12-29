module

public import GiantVortex.Frozen.InterfaceUniformTailsV1
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace GiantVortex.InterfaceJacobiCoefficients

@[expose] noncomputable def q11 (β : Ioo (0 : ℝ) 4) (y : ℝ) : ℝ :=
  (interfaceOrbit β).2 y ^ 2 + 3 * (β : ℝ) * ((interfaceOrbit β).1 y ^ 2 - 1)

@[expose] noncomputable def q12 (β : Ioo (0 : ℝ) 4) (y : ℝ) : ℝ :=
  2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y

@[expose] noncomputable def q21 (β : Ioo (0 : ℝ) 4) (y : ℝ) : ℝ :=
  4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y

@[expose] noncomputable def q22 (β : Ioo (0 : ℝ) 4) (y : ℝ) : ℝ :=
  2 * ((interfaceOrbit β).1 y ^ 2 - 1)

/-- The entire four-coefficient application surface is literal. -/
theorem coefficients_apply (β : Ioo (0 : ℝ) 4) (y : ℝ) :
    q11 β y = (interfaceOrbit β).2 y ^ 2 +
      3 * (β : ℝ) * ((interfaceOrbit β).1 y ^ 2 - 1) ∧
    q12 β y = 2 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y ∧
    q21 β y = 4 * (interfaceOrbit β).2 y * (interfaceOrbit β).1 y ∧
    q22 β y = 2 * ((interfaceOrbit β).1 y ^ 2 - 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem orbit_solution (β : Ioo (0 : ℝ) 4) :
    InterfaceSolution β (interfaceOrbit β) :=
  ((interfaceOrbit_characterization β).1 _).mpr rfl

/-- Global coefficient C² regularity follows from the actual canonical BVP. -/
theorem coefficients_contDiff (β : Ioo (0 : ℝ) 4) :
    ContDiff ℝ 2 (q11 β) ∧ ContDiff ℝ 2 (q12 β) ∧
      ContDiff ℝ 2 (q21 β) ∧ ContDiff ℝ 2 (q22 β) := by
  have hΦ := (orbit_solution β).1
  have hΓ := (orbit_solution β).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hΓ.pow 2).add (contDiff_const.mul ((hΦ.pow 2).sub contDiff_const))
  · exact (contDiff_const.mul hΓ).mul hΦ
  · exact (contDiff_const.mul hΓ).mul hΦ
  · exact contDiff_const.mul ((hΦ.pow 2).sub contDiff_const)

/-- The actual time derivatives preserve the asymmetric couplings 2 and 4. -/
theorem hasDerivAt_coefficients (β : Ioo (0 : ℝ) 4) (y : ℝ) :
    HasDerivAt (q11 β)
      (2 * (interfaceOrbit β).2 y * deriv (interfaceOrbit β).2 y +
        6 * (β : ℝ) * (interfaceOrbit β).1 y * deriv (interfaceOrbit β).1 y) y ∧
    HasDerivAt (q12 β)
      (2 * deriv (interfaceOrbit β).2 y * (interfaceOrbit β).1 y +
        2 * (interfaceOrbit β).2 y * deriv (interfaceOrbit β).1 y) y ∧
    HasDerivAt (q21 β)
      (4 * deriv (interfaceOrbit β).2 y * (interfaceOrbit β).1 y +
        4 * (interfaceOrbit β).2 y * deriv (interfaceOrbit β).1 y) y ∧
    HasDerivAt (q22 β)
      (4 * (interfaceOrbit β).1 y * deriv (interfaceOrbit β).1 y) y := by
  have hΦ := ((orbit_solution β).1.differentiable (by decide) y).hasDerivAt
  have hΓ := ((orbit_solution β).2.1.differentiable (by decide) y).hasDerivAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hΓ.fun_pow 2).fun_add
      (((hΦ.fun_pow 2).sub_const 1).const_mul (3 * (β : ℝ)))).congr_deriv (by ring)
  · exact ((hΓ.const_mul 2).fun_mul hΦ).congr_deriv (by ring)
  · exact ((hΓ.const_mul 4).fun_mul hΦ).congr_deriv (by ring)
  · exact (((hΦ.fun_pow 2).sub_const 1).const_mul 2).congr_deriv (by ring)

/-- Full actual derivative formulas, with no background derivative premise. -/
theorem deriv_coefficients (β : Ioo (0 : ℝ) 4) (y : ℝ) :
    deriv (q11 β) y =
      2 * (interfaceOrbit β).2 y * deriv (interfaceOrbit β).2 y +
        6 * (β : ℝ) * (interfaceOrbit β).1 y * deriv (interfaceOrbit β).1 y ∧
    deriv (q12 β) y =
      2 * deriv (interfaceOrbit β).2 y * (interfaceOrbit β).1 y +
        2 * (interfaceOrbit β).2 y * deriv (interfaceOrbit β).1 y ∧
    deriv (q21 β) y =
      4 * deriv (interfaceOrbit β).2 y * (interfaceOrbit β).1 y +
        4 * (interfaceOrbit β).2 y * deriv (interfaceOrbit β).1 y ∧
    deriv (q22 β) y =
      4 * (interfaceOrbit β).1 y * deriv (interfaceOrbit β).1 y := by
  have hd := hasDerivAt_coefficients β y
  exact ⟨hd.1.deriv, hd.2.1.deriv, hd.2.2.1.deriv, hd.2.2.2.deriv⟩

private theorem numeric_eight_term_bound (b p g v w B E : ℝ)
    (hb : 0 ≤ b) (hb4 : b ≤ 4) (hp : |p| ≤ 1)
    (hd : |1 - p| ≤ B * E) (hg : |g| ≤ B * E)
    (hv : |v| ≤ B * E) (hw : |w| ≤ B * E)
    (hB : 1 ≤ B) (hE : 0 ≤ E) (hE1 : E ≤ 1) :
    |g ^ 2 + 3 * b * (p ^ 2 - 1)| + |2 * g * p| + |4 * g * p| +
        |2 * (p ^ 2 - 1)| + |2 * g * w + 6 * b * p * v| +
        |2 * w * p + 2 * g * v| + |4 * w * p + 4 * g * v| + |4 * p * v| ≤
      100 * B ^ 2 * E := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hBE : 0 ≤ B * E := mul_nonneg hB0 hE
  have hEsq : E ^ 2 ≤ E := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hE1 hE
  have hprod (x z : ℝ) (hx : |x| ≤ B * E) (hz : |z| ≤ B * E) :
      |x * z| ≤ B ^ 2 * E := by
    calc
      |x * z| = |x| * |z| := abs_mul _ _
      _ ≤ (B * E) * (B * E) := mul_le_mul hx hz (abs_nonneg z) hBE
      _ = B ^ 2 * E ^ 2 := by ring
      _ ≤ B ^ 2 * E := mul_le_mul_of_nonneg_left hEsq (sq_nonneg B)
  have hpfac (x : ℝ) (hx : |x| ≤ B * E) : |p * x| ≤ B * E := by
    simpa only [abs_mul, one_mul] using mul_le_mul hp hx (abs_nonneg x) zero_le_one
  have hxpfac (x : ℝ) (hx : |x| ≤ B * E) : |x * p| ≤ B * E := by
    rw [mul_comm x p]
    exact hpfac x hx
  have hscale (d x C : ℝ) (hd0 : 0 ≤ d) (hx : |x| ≤ C) : |d * x| ≤ d * C := by
    rw [abs_mul, abs_of_nonneg hd0]
    exact mul_le_mul_of_nonneg_left hx hd0
  have hscale_prod (d x z C : ℝ) (hd0 : 0 ≤ d) (hxz : |x * z| ≤ C) :
      |d * x * z| ≤ d * C := by
    simpa only [mul_assoc] using hscale d (x * z) C hd0 hxz
  have hbabs : |b| ≤ 4 := by rw [abs_of_nonneg hb]; exact hb4
  have hbmul (x C : ℝ) (hx : |x| ≤ C) : |b * x| ≤ 4 * C := by
    rw [abs_mul]
    exact mul_le_mul hbabs hx (abs_nonneg x) (by norm_num)
  have hpadd : |p + 1| ≤ 2 := by
    have h := abs_add_le p 1
    norm_num only [abs_one] at h
    linarith only [h, hp]
  have hpm : |p - 1| ≤ B * E := by rwa [abs_sub_comm]
  have hsqdef : |p ^ 2 - 1| ≤ 2 * B * E := by
    calc
      |p ^ 2 - 1| = |(p - 1) * (p + 1)| := congrArg abs (by ring)
      _ = |p - 1| * |p + 1| := abs_mul _ _
      _ ≤ (B * E) * 2 := mul_le_mul hpm hpadd (abs_nonneg _) hBE
      _ = 2 * B * E := by ring
  have hgsq : |g ^ 2| ≤ B ^ 2 * E := by
    simpa only [pow_two] using hprod g g hg hg
  have hq11b : |3 * b * (p ^ 2 - 1)| ≤ 3 * (4 * (2 * B * E)) := by
    calc
      _ = |(3 : ℝ) * (b * (p ^ 2 - 1))| := congrArg abs (by ring)
      _ ≤ _ := hscale 3 _ _ (by norm_num) (hbmul _ _ hsqdef)
  have hq12 := hscale_prod 2 g p (B * E) (by norm_num) (hxpfac g hg)
  have hq21 := hscale_prod 4 g p (B * E) (by norm_num) (hxpfac g hg)
  have hq22 := hscale 2 (p ^ 2 - 1) (2 * B * E) (by norm_num) hsqdef
  have hd11a := hscale_prod 2 g w (B ^ 2 * E) (by norm_num) (hprod g w hg hw)
  have hd11b : |6 * b * p * v| ≤ 6 * (4 * (B * E)) := by
    calc
      _ = |(6 : ℝ) * (b * (p * v))| := congrArg abs (by ring)
      _ ≤ _ := hscale 6 _ _ (by norm_num) (hbmul _ _ (hpfac v hv))
  have hd12a := hscale_prod 2 w p (B * E) (by norm_num) (hxpfac w hw)
  have hd12b := hscale_prod 2 g v (B ^ 2 * E) (by norm_num) (hprod g v hg hv)
  have hd21a := hscale_prod 4 w p (B * E) (by norm_num) (hxpfac w hw)
  have hd21b := hscale_prod 4 g v (B ^ 2 * E) (by norm_num) (hprod g v hg hv)
  have hd22 := hscale_prod 4 p v (B * E) (by norm_num) (hpfac v hv)
  have htotal :
      |g ^ 2 + 3 * b * (p ^ 2 - 1)| + |2 * g * p| + |4 * g * p| +
          |2 * (p ^ 2 - 1)| + |2 * g * w + 6 * b * p * v| +
          |2 * w * p + 2 * g * v| + |4 * w * p + 4 * g * v| + |4 * p * v| ≤
        (9 * B ^ 2 + 68 * B) * E := by
    linarith only [hgsq, hq11b, hq12, hq21, hq22, hd11a, hd11b, hd12a, hd12b,
      hd21a, hd21b, hd22, abs_add_le (g ^ 2) (3 * b * (p ^ 2 - 1)),
      abs_add_le (2 * g * w) (6 * b * p * v), abs_add_le (2 * w * p) (2 * g * v),
      abs_add_le (4 * w * p) (4 * g * v)]
  have hBsq : B ≤ B ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hB hB0
  have hgap : 9 * B ^ 2 + 68 * B ≤ 100 * B ^ 2 := by
    nlinarith only [hBsq, sq_nonneg B]
  exact htotal.trans (mul_le_mul_of_nonneg_right hgap hE)

/-- One positive rate and one constant bound the sum of all literal
coefficients and actual first time derivatives, uniformly in the entire
relatively compact parameter set. Empty parameter sets are allowed. -/
theorem exists_uniform_right_tail_bound
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact (closure J)) :
    ∃ γ M : ℝ, 0 < γ ∧ 0 < M ∧ ∀ β ∈ J, ∀ y : ℝ, 1 ≤ y →
      |q11 β y| + |q12 β y| + |q21 β y| + |q22 β y| +
          |deriv (q11 β) y| + |deriv (q12 β) y| +
          |deriv (q21 β) y| + |deriv (q22 β) y| ≤ M * Real.exp (-γ * y) := by
  obtain ⟨N, hN⟩ := interface_uniform_tails
  obtain ⟨c, hc, hest, _⟩ := hN J hJ
  obtain ⟨C₀, hC₀, hzero⟩ := hest 0
  obtain ⟨C₁, hC₁, hone⟩ := hest 1
  let B : ℝ := C₀ + C₁ + 1
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hC₀, hC₁]
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hC₀B : C₀ ≤ B := by dsimp only [B]; linarith only [hC₁]
  have hC₁B : C₁ ≤ B := by dsimp only [B]; linarith only [hC₀]
  refine ⟨c, 100 * B ^ 2, hc, by positivity, ?_⟩
  intro β hβ y hy
  let E : ℝ := Real.exp (-c * y)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hc, hy])
  have hv₀ : |1 - (interfaceOrbit β).1 y| + |(interfaceOrbit β).2 y| ≤ B * E := by
    have h := (hzero β hβ).2 y hy
    simp only [iteratedDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₀B hE.le)
  have hv₁ : |deriv (interfaceOrbit β).1 y| + |deriv (interfaceOrbit β).2 y| ≤ B * E := by
    have h := (hone β hβ).2 y hy
    simp only [iteratedDeriv_one, deriv_const_sub, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₁B hE.le)
  have hd : |1 - (interfaceOrbit β).1 y| ≤ B * E := by
    linarith only [hv₀, abs_nonneg ((interfaceOrbit β).2 y)]
  have hg : |(interfaceOrbit β).2 y| ≤ B * E := by
    linarith only [hv₀, abs_nonneg (1 - (interfaceOrbit β).1 y)]
  have hv : |deriv (interfaceOrbit β).1 y| ≤ B * E := by
    linarith only [hv₁, abs_nonneg (deriv (interfaceOrbit β).2 y)]
  have hw : |deriv (interfaceOrbit β).2 y| ≤ B * E := by
    linarith only [hv₁, abs_nonneg (deriv (interfaceOrbit β).1 y)]
  have hs := (interfaceOrbit_characterization β).2.1 y
  have hp : |(interfaceOrbit β).1 y| ≤ 1 := by
    rw [abs_of_pos hs.1]
    exact hs.2.1.le
  have hbound := numeric_eight_term_bound (β : ℝ) ((interfaceOrbit β).1 y)
    ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)
    B E β.property.1.le β.property.2.le hp hd hg hv hw hB hE.le hE1
  have hder := deriv_coefficients β y
  rw [hder.1, hder.2.1, hder.2.2.1, hder.2.2.2]
  simpa only [q11, q12, q21, q22] using hbound

end GiantVortex.InterfaceJacobiCoefficients

end
