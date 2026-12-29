module

public import GiantVortex.IteratedLeibnizBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

public section

open scoped ContDiff

namespace GiantVortex.InterfaceAllOrderLeft

private theorem higher_deriv (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv (n + 2) f = iteratedDeriv n (deriv (deriv f)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']

private theorem three_factor_envelope
    {n D : ℕ} {y p E A B : ℝ} {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfbound : ∀ j ≤ n, |iteratedDeriv j f y| ≤ B * p ^ D)
    (hgbound : ∀ j ≤ n, |iteratedDeriv j g y| ≤ B * p ^ D)
    (hhbound : ∀ j ≤ n, |iteratedDeriv j h y| ≤ A * p ^ D * E) :
    |iteratedDeriv n (fun t => f t * g t * h t) y| ≤
      (4 : ℝ) ^ n * B ^ 2 * A * p ^ (3 * D) * E := by
  have hBp : 0 ≤ B * p ^ D := mul_nonneg hB (pow_nonneg hp D)
  have hAp : 0 ≤ A * p ^ D * E :=
    mul_nonneg (mul_nonneg hA (pow_nonneg hp D)) hE
  calc
    |iteratedDeriv n (fun t => f t * g t * h t) y| ≤
        (4 : ℝ) ^ n * (B * p ^ D) * (B * p ^ D) * (A * p ^ D * E) :=
      IteratedLeibnizBounds.abs_iteratedDeriv_mul_three_le
        ((contDiff_infty.mp hf n).contDiffAt)
        ((contDiff_infty.mp hg n).contDiffAt)
        ((contDiff_infty.mp hh n).contDiffAt)
        hBp hBp hAp hfbound hgbound hhbound
    _ = _ := by
      rw [show 3 * D = D * 3 by omega, pow_mul]
      ring

private theorem next_order_bound
    {β y p E A : ℝ} {n D : ℕ} {Φ Γ : ℝ → ℝ}
    (hβ : 0 ≤ β ∧ β ≤ 4) (hΦ : ContDiff ℝ ∞ Φ) (hΓ : ContDiff ℝ ∞ Γ)
    (hode : ∀ t : ℝ,
      deriv (deriv Φ) t = Γ t ^ 2 * Φ t + β * Φ t * (Φ t ^ 2 - 1) ∧
      deriv (deriv Γ) t = 2 * Γ t * Φ t ^ 2)
    (hp : 1 ≤ p) (hyp : |y| ≤ p) (hE : 0 ≤ E) (hEone : E ≤ 1)
    (hD : 1 ≤ D) (hA : 0 ≤ A)
    (hbound : ∀ j ≤ n,
      |iteratedDeriv j Φ y| +
        |iteratedDeriv j (fun t => Γ t + Real.sqrt β * t) y| ≤ A * p ^ D * E) :
    |iteratedDeriv (n + 2) Φ y| +
        |iteratedDeriv (n + 2) (fun t => Γ t + Real.sqrt β * t) y| ≤
      (7 * (4 : ℝ) ^ n * (A + 2) ^ 2 * A + 4 * A) * p ^ (3 * D) * E := by
  let g : ℝ → ℝ := fun t => Γ t + Real.sqrt β * t
  have hp0 : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 1).trans hp
  have hpD : 0 ≤ p ^ D := pow_nonneg hp0 D
  have hpDge : p ≤ p ^ D := by
    simpa only [pow_one] using (pow_le_pow_right₀ hp hD : p ^ 1 ≤ p ^ D)
  have hroot : Real.sqrt β ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by nlinarith only [hβ.2]⟩
  have hphi (j : ℕ) (hj : j ≤ n) : |iteratedDeriv j Φ y| ≤ A * p ^ D * E := by
    linarith only [hbound j hj, abs_nonneg (iteratedDeriv j g y)]
  have hrem (j : ℕ) (hj : j ≤ n) : |iteratedDeriv j g y| ≤ A * p ^ D * E := by
    linarith only [hbound j hj, abs_nonneg (iteratedDeriv j Φ y)]
  have hdecay : A * p ^ D * E ≤ A * p ^ D := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hEone (mul_nonneg hA hpD)
  have hphiRaw : ∀ j ≤ n, |iteratedDeriv j Φ y| ≤ (A + 2) * p ^ D := by
    intro j hj
    calc
      |iteratedDeriv j Φ y| ≤ A * p ^ D := (hphi j hj).trans hdecay
      _ ≤ (A + 2) * p ^ D := mul_le_mul_of_nonneg_right (by linarith) hpD
  have hid (j : ℕ) : |iteratedDeriv j (fun t : ℝ => t) y| ≤ p := by
    rw [iteratedDeriv_fun_id]
    split_ifs
    · exact hyp
    · simpa only [abs_one] using hp
    · simpa only [abs_zero] using hp0
  have haffine (j : ℕ) : iteratedDeriv j g y = iteratedDeriv j Γ y +
      Real.sqrt β * iteratedDeriv j (fun t : ℝ => t) y := by
    change iteratedDeriv j (fun t => Γ t + Real.sqrt β * t) y = _
    rw [iteratedDeriv_fun_add (contDiff_infty.mp hΓ j).contDiffAt
      ((contDiff_const.mul contDiff_id : ContDiff ℝ j (fun t : ℝ => Real.sqrt β * t)).contDiffAt),
      iteratedDeriv_const_mul_field]
  have hgammaRaw : ∀ j ≤ n, |iteratedDeriv j Γ y| ≤ (A + 2) * p ^ D := by
    intro j hj
    have hrepr : iteratedDeriv j Γ y = iteratedDeriv j g y -
        Real.sqrt β * iteratedDeriv j (fun t : ℝ => t) y := by
      linarith only [haffine j]
    have hlinear : Real.sqrt β * |iteratedDeriv j (fun t : ℝ => t) y| ≤ 2 * p ^ D :=
      (mul_le_mul hroot (hid j) (abs_nonneg _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hpDge (by norm_num))
    rw [hrepr]
    calc
      |iteratedDeriv j g y - Real.sqrt β * iteratedDeriv j (fun t : ℝ => t) y| ≤
          |iteratedDeriv j g y| +
            Real.sqrt β * |iteratedDeriv j (fun t : ℝ => t) y| := by
        simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)] using
          abs_sub (iteratedDeriv j g y) (Real.sqrt β * iteratedDeriv j (fun t : ℝ => t) y)
      _ ≤ A * p ^ D + 2 * p ^ D := add_le_add ((hrem j hj).trans hdecay) hlinear
      _ = (A + 2) * p ^ D := by ring
  let T1 : ℝ → ℝ := fun t => Γ t * Γ t * Φ t
  let T2 : ℝ → ℝ := fun t => Φ t * Φ t * Φ t
  let T3 : ℝ → ℝ := fun t => Γ t * Φ t * Φ t
  let R : ℝ := (4 : ℝ) ^ n * (A + 2) ^ 2 * A * p ^ (3 * D) * E
  have hT1 : |iteratedDeriv n T1 y| ≤ R :=
    three_factor_envelope hΓ hΓ hΦ hp0 hE hA (by linarith)
      hgammaRaw hgammaRaw hphi
  have hT2 : |iteratedDeriv n T2 y| ≤ R :=
    three_factor_envelope hΦ hΦ hΦ hp0 hE hA (by linarith)
      hphiRaw hphiRaw hphi
  have hT3 : |iteratedDeriv n T3 y| ≤ R :=
    three_factor_envelope hΓ hΦ hΦ hp0 hE hA (by linarith)
      hgammaRaw hphiRaw hphi
  have hPhiODE : deriv (deriv Φ) = fun t => T1 t + β * T2 t - β * Φ t := by
    funext t
    rw [(hode t).1]
    dsimp only [T1, T2]
    ring
  have hΓtwo : ContDiff ℝ 2 Γ := contDiff_infty.mp hΓ 2
  have hgd : deriv g = fun t => deriv Γ t + Real.sqrt β := by
    funext t
    simpa only [g, id_eq, mul_one] using
      ((hΓtwo.differentiable (by norm_num) t).hasDerivAt.fun_add
        ((hasDerivAt_id t).const_mul (Real.sqrt β))).deriv
  have hgdd (t : ℝ) : deriv (deriv g) t = deriv (deriv Γ) t := by
    rw [hgd]
    exact ((hΓtwo.differentiable_deriv_two t).hasDerivAt.add_const _).deriv
  have hGaugeODE : deriv (deriv g) = fun t => 2 * T3 t := by
    funext t
    rw [hgdd, (hode t).2]
    dsimp only [T3]
    ring
  have hΦn := (contDiff_infty.mp hΦ n).contDiffAt (x := y)
  have hΓn := (contDiff_infty.mp hΓ n).contDiffAt (x := y)
  have hT1n : ContDiffAt ℝ n T1 y := (hΓn.mul hΓn).mul hΦn
  have hT2n : ContDiffAt ℝ n T2 y := (hΦn.mul hΦn).mul hΦn
  have hPhiJet : iteratedDeriv (n + 2) Φ y =
      iteratedDeriv n T1 y + β * iteratedDeriv n T2 y - β * iteratedDeriv n Φ y := by
    rw [higher_deriv, hPhiODE,
      iteratedDeriv_fun_sub (hT1n.add (contDiffAt_const.mul hT2n))
        (contDiffAt_const.mul hΦn),
      iteratedDeriv_fun_add hT1n (contDiffAt_const.mul hT2n),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hGaugeJet : iteratedDeriv (n + 2) g y = 2 * iteratedDeriv n T3 y := by
    rw [higher_deriv, hGaugeODE, iteratedDeriv_const_mul_field]
  have hbetaT2 : |β * iteratedDeriv n T2 y| ≤ 4 * R := by
    rw [abs_mul, abs_of_nonneg hβ.1]
    exact mul_le_mul hβ.2 hT2 (abs_nonneg _) (by norm_num)
  have hbetaPhi : |β * iteratedDeriv n Φ y| ≤ 4 * (A * p ^ D * E) := by
    rw [abs_mul, abs_of_nonneg hβ.1]
    exact mul_le_mul hβ.2 (hphi n le_rfl) (abs_nonneg _) (by norm_num)
  have hPhiBound : |iteratedDeriv (n + 2) Φ y| ≤ 5 * R + 4 * A * p ^ D * E := by
    rw [hPhiJet]
    have hsub := abs_sub (iteratedDeriv n T1 y + β * iteratedDeriv n T2 y)
      (β * iteratedDeriv n Φ y)
    have hadd := abs_add_le (iteratedDeriv n T1 y) (β * iteratedDeriv n T2 y)
    nlinarith only [hsub, hadd, hT1, hbetaT2, hbetaPhi]
  have hGaugeBound : |iteratedDeriv (n + 2) g y| ≤ 2 * R := by
    rw [hGaugeJet, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hT3 (by norm_num)
  have hpowers : p ^ D ≤ p ^ (3 * D) := pow_le_pow_right₀ hp (by omega)
  have hlinear : 4 * A * p ^ D * E ≤ 4 * A * p ^ (3 * D) * E :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpowers (mul_nonneg (by norm_num) hA)) hE
  change |iteratedDeriv (n + 2) Φ y| + |iteratedDeriv (n + 2) g y| ≤ _
  dsimp only [R] at hPhiBound hGaugeBound
  nlinarith only [hPhiBound, hGaugeBound, hlinear]

/-- Common order0/1 bounds for a smooth family of literal interface ODE
pairs imply all-order Gaussian left bounds with the same positive rate.
The positive constant for each order is chosen before the family index. -/
theorem exists_uniform_iterated_left_bound
    (I : Type*) (β : I → ℝ) (Φ Γ : I → ℝ → ℝ)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 4)
    (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i))
    (hode : ∀ i, ∀ y : ℝ,
      deriv (deriv (Φ i)) y = Γ i y ^ 2 * Φ i y + β i * Φ i y * (Φ i y ^ 2 - 1) ∧
      deriv (deriv (Γ i)) y = 2 * Γ i y * Φ i y ^ 2)
    (c C0 : ℝ) (hc : 0 < c) (hC0 : 0 < C0)
    (hbase : ∀ i, ∀ y ≤ -1,
      |Φ i y| + |deriv (Φ i) y| + |Γ i y + Real.sqrt (β i) * y| +
        |deriv (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
          C0 * Real.exp (-c * y ^ 2)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≤ -1,
      |iteratedDeriv k (Φ i) y| +
        |iteratedDeriv k (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
      C * Real.sqrt (1 + y ^ 2) ^ (3 ^ k) * Real.exp (-c * y ^ 2) := by
  have hweight (y : ℝ) : 1 ≤ Real.sqrt (1 + y ^ 2) ∧
      |y| ≤ Real.sqrt (1 + y ^ 2) ∧
      0 ≤ Real.exp (-c * y ^ 2) ∧ Real.exp (-c * y ^ 2) ≤ 1 := by
    refine ⟨Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg y]),
      Real.abs_le_sqrt (by linarith), (Real.exp_pos _).le, ?_⟩
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg y)
  have hbaseJets (i : I) (y : ℝ) (hy : y ≤ -1) (j : ℕ) (hj : j ≤ 1) :
      |iteratedDeriv j (Φ i) y| +
        |iteratedDeriv j (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
      C0 * Real.exp (-c * y ^ 2) := by
    have hh := hbase i y hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [iteratedDeriv_zero, iteratedDeriv_zero]
      linarith only [hh, abs_nonneg (deriv (Φ i) y),
        abs_nonneg (deriv (fun t => Γ i t + Real.sqrt (β i) * t) y)]
    · rw [iteratedDeriv_one, iteratedDeriv_one]
      linarith only [hh, abs_nonneg (Φ i y), abs_nonneg (Γ i y + Real.sqrt (β i) * y)]
  have hsmall (k : ℕ) (hk : k ≤ 1) : ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ y ≤ -1,
      ∀ j ≤ k, |iteratedDeriv j (Φ i) y| +
        |iteratedDeriv j (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
      A * Real.sqrt (1 + y ^ 2) ^ (3 ^ k) * Real.exp (-c * y ^ 2) := by
    refine ⟨C0, hC0, ?_⟩
    intro i y hy j hj
    obtain ⟨hp, _hyp, hE, _hEone⟩ := hweight y
    have hpow : 1 ≤ Real.sqrt (1 + y ^ 2) ^ (3 ^ k) := one_le_pow₀ hp
    calc
      |iteratedDeriv j (Φ i) y| +
          |iteratedDeriv j (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
          C0 * Real.exp (-c * y ^ 2) := hbaseJets i y hy j (hj.trans hk)
      _ = C0 * 1 * Real.exp (-c * y ^ 2) := by ring
      _ ≤ C0 * Real.sqrt (1 + y ^ 2) ^ (3 ^ k) * Real.exp (-c * y ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC0.le) hE
  have hstrong : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ y ≤ -1,
      ∀ j ≤ k, |iteratedDeriv j (Φ i) y| +
        |iteratedDeriv j (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
      A * Real.sqrt (1 + y ^ 2) ^ (3 ^ k) * Real.exp (-c * y ^ 2) := by
    intro k
    induction k with
    | zero => exact hsmall 0 (by omega)
    | succ k ih =>
      cases k with
      | zero => exact hsmall 1 le_rfl
      | succ n =>
        obtain ⟨A, hA, hbound⟩ := ih
        let L : ℝ := 7 * (4 : ℝ) ^ n * (A + 2) ^ 2 * A + 4 * A
        let K : ℝ := A + L + 1
        have hL : 0 ≤ L := by dsimp only [L]; positivity
        have hK : 0 < K := by dsimp only [K]; positivity
        have hAK : A ≤ K := by dsimp only [K]; linarith only [hL]
        have hLK : L ≤ K := by dsimp only [K]; linarith only [hA]
        refine ⟨K, hK, ?_⟩
        intro i y hy j hj
        let p : ℝ := Real.sqrt (1 + y ^ 2)
        let E : ℝ := Real.exp (-c * y ^ 2)
        let D : ℕ := 3 ^ (n + 1)
        obtain ⟨hp, hyp, hE, hEone⟩ := hweight y
        have hD : 1 ≤ D := by
          dsimp only [D]
          have hh : 0 < (3 : ℕ) ^ (n + 1) := pow_pos (by norm_num) _
          omega
        have hdegree : 3 ^ (n + 2) = 3 * D := by
          change 3 ^ ((n + 1) + 1) = 3 * 3 ^ (n + 1)
          rw [pow_succ]
          omega
        change |iteratedDeriv j (Φ i) y| +
          |iteratedDeriv j (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
            K * p ^ (3 ^ (n + 2)) * E
        rw [hdegree]
        have hp0 : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 1).trans hp
        have hgrow : p ^ D ≤ p ^ (3 * D) := pow_le_pow_right₀ hp (by omega)
        by_cases hjold : j ≤ n + 1
        · have hold := hbound i y hy j hjold
          change |iteratedDeriv j (Φ i) y| +
            |iteratedDeriv j (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤ A * p ^ D * E at hold
          calc
            |iteratedDeriv j (Φ i) y| +
                |iteratedDeriv j (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤ A * p ^ D * E := hold
            _ ≤ A * p ^ (3 * D) * E :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrow hA.le) hE
            _ ≤ K * p ^ (3 * D) * E :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hAK (pow_nonneg hp0 _)) hE
        · have hjnew : j = n + 2 := by omega
          subst j
          have hnext := next_order_bound (n := n) (D := D) (β := β i)
            (Φ := Φ i) (Γ := Γ i) (y := y) (p := p) (E := E) (A := A)
            (hβ i) (hΦ i) (hΓ i) (hode i) hp hyp hE hEone hD hA.le
            (fun l hl => hbound i y hy l (hl.trans (Nat.le_succ n)))
          change |iteratedDeriv (n + 2) (Φ i) y| +
            |iteratedDeriv (n + 2) (fun t => Γ i t + Real.sqrt (β i) * t) y| ≤
              L * p ^ (3 * D) * E at hnext
          exact hnext.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hLK (pow_nonneg hp0 _)) hE)
  intro k
  obtain ⟨C, hC, h⟩ := hstrong k
  exact ⟨C, hC, fun i y hy => h i y hy k le_rfl⟩

end GiantVortex.InterfaceAllOrderLeft

end
