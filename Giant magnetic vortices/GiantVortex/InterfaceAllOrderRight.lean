module

public import GiantVortex.IteratedLeibnizBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

public section

open scoped ContDiff

namespace GiantVortex.InterfaceAllOrderRight

private theorem higher_deriv (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv (n + 2) f = iteratedDeriv n (deriv (deriv f)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']

private theorem three_factor_envelope
    {n : ℕ} {y E A H : ℝ} {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hfbound : ∀ j ≤ n, |iteratedDeriv j f y| ≤ H)
    (hgbound : ∀ j ≤ n, |iteratedDeriv j g y| ≤ H)
    (hhbound : ∀ j ≤ n, |iteratedDeriv j h y| ≤ A * E) :
    |iteratedDeriv n (fun t => f t * g t * h t) y| ≤
      (4 : ℝ) ^ n * H ^ 2 * A * E := by
  calc
    |iteratedDeriv n (fun t => f t * g t * h t) y| ≤
        (4 : ℝ) ^ n * H * H * (A * E) :=
      IteratedLeibnizBounds.abs_iteratedDeriv_mul_three_le
        ((contDiff_infty.mp hf n).contDiffAt)
        ((contDiff_infty.mp hg n).contDiffAt)
        ((contDiff_infty.mp hh n).contDiffAt)
        hH hH (mul_nonneg hA hE) hfbound hgbound hhbound
    _ = _ := by ring

private theorem abs_const_jet_le {y v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    |iteratedDeriv j (fun _ : ℝ => v) y| ≤ v := by
  rw [iteratedDeriv_const]
  split_ifs
  · exact (abs_of_nonneg hv).le
  · simpa only [abs_zero] using hv

private theorem next_order_bound
    {β y E A : ℝ} {n : ℕ} {Φ Γ : ℝ → ℝ}
    (hβ : 0 ≤ β ∧ β ≤ 4) (hΦ : ContDiff ℝ ∞ Φ) (hΓ : ContDiff ℝ ∞ Γ)
    (hode : ∀ t : ℝ,
      deriv (deriv Φ) t = Γ t ^ 2 * Φ t + β * Φ t * (Φ t ^ 2 - 1) ∧
      deriv (deriv Γ) t = 2 * Γ t * Φ t ^ 2)
    (hE : 0 ≤ E) (hEone : E ≤ 1) (hA : 0 ≤ A)
    (hbound : ∀ j ≤ n,
      |iteratedDeriv j (fun t => 1 - Φ t) y| + |iteratedDeriv j Γ y| ≤ A * E) :
    |iteratedDeriv (n + 2) (fun t => 1 - Φ t) y| +
        |iteratedDeriv (n + 2) Γ y| ≤
      (7 * (4 : ℝ) ^ n * (A + 2) ^ 2 * A) * E := by
  let u : ℝ → ℝ := fun t => 1 - Φ t
  let v : ℝ → ℝ := fun t => 1 + Φ t
  have hu : ContDiff ℝ ∞ u := contDiff_const.sub hΦ
  have hv : ContDiff ℝ ∞ v := contDiff_const.add hΦ
  have huDecay : ∀ j ≤ n, |iteratedDeriv j u y| ≤ A * E := by
    intro j hj
    linarith only [hbound j hj, abs_nonneg (iteratedDeriv j Γ y)]
  have hΓDecay : ∀ j ≤ n, |iteratedDeriv j Γ y| ≤ A * E := by
    intro j hj
    linarith only [hbound j hj, abs_nonneg (iteratedDeriv j u y)]
  have hAE : A * E ≤ A := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hEone hA
  have hΦrepr : Φ = fun t => 1 - u t := by funext t; dsimp only [u]; ring
  have hvrepr : v = fun t => 2 - u t := by funext t; dsimp only [u, v]; ring
  have hΦRaw : ∀ j ≤ n, |iteratedDeriv j Φ y| ≤ A + 2 := by
    intro j hj
    have hjet : iteratedDeriv j Φ y =
        iteratedDeriv j (fun _ : ℝ => (1 : ℝ)) y - iteratedDeriv j u y := by
      rw [hΦrepr]
      exact iteratedDeriv_fun_sub contDiffAt_const (contDiff_infty.mp hu j).contDiffAt
    rw [hjet]
    have htriangle := abs_sub (iteratedDeriv j (fun _ : ℝ => (1 : ℝ)) y) (iteratedDeriv j u y)
    have hconst := abs_const_jet_le (y := y) (by norm_num : (0 : ℝ) ≤ 1) j
    linarith only [htriangle, hconst, (huDecay j hj).trans hAE]
  have hvRaw : ∀ j ≤ n, |iteratedDeriv j v y| ≤ A + 2 := by
    intro j hj
    have hjet : iteratedDeriv j v y =
        iteratedDeriv j (fun _ : ℝ => (2 : ℝ)) y - iteratedDeriv j u y := by
      rw [hvrepr]
      exact iteratedDeriv_fun_sub contDiffAt_const (contDiff_infty.mp hu j).contDiffAt
    rw [hjet]
    have htriangle := abs_sub (iteratedDeriv j (fun _ : ℝ => (2 : ℝ)) y) (iteratedDeriv j u y)
    have hconst := abs_const_jet_le (y := y) (by norm_num : (0 : ℝ) ≤ 2) j
    linarith only [htriangle, hconst, (huDecay j hj).trans hAE]
  have hΓRaw : ∀ j ≤ n, |iteratedDeriv j Γ y| ≤ A + 2 := by
    intro j hj
    linarith only [(hΓDecay j hj).trans hAE]
  let T1 : ℝ → ℝ := fun t => Γ t * Φ t * Γ t
  let T2 : ℝ → ℝ := fun t => Φ t * v t * u t
  let T3 : ℝ → ℝ := fun t => Φ t * Φ t * Γ t
  let R : ℝ := (4 : ℝ) ^ n * (A + 2) ^ 2 * A * E
  have hT1 : |iteratedDeriv n T1 y| ≤ R :=
    three_factor_envelope hΓ hΦ hΓ hE hA (by linarith)
      hΓRaw hΦRaw hΓDecay
  have hT2 : |iteratedDeriv n T2 y| ≤ R :=
    three_factor_envelope hΦ hv hu hE hA (by linarith)
      hΦRaw hvRaw huDecay
  have hT3 : |iteratedDeriv n T3 y| ≤ R :=
    three_factor_envelope hΦ hΦ hΓ hE hA (by linarith)
      hΦRaw hΦRaw hΓDecay
  have hud : deriv u = fun t => -deriv Φ t := by
    change deriv (fun t => 1 - Φ t) = fun t => -deriv Φ t
    exact deriv_const_sub' 1
  have hudd (t : ℝ) : deriv (deriv u) t = -deriv (deriv Φ) t := by
    rw [hud, deriv.fun_neg]
  have huODE : deriv (deriv u) = fun t => -T1 t + β * T2 t := by
    funext t
    rw [hudd, (hode t).1]
    dsimp only [T1, T2, u, v]
    ring
  have hΓODE : deriv (deriv Γ) = fun t => 2 * T3 t := by
    funext t
    rw [(hode t).2]
    dsimp only [T3]
    ring
  have hΦn := (contDiff_infty.mp hΦ n).contDiffAt (x := y)
  have hΓn := (contDiff_infty.mp hΓ n).contDiffAt (x := y)
  have hun := (contDiff_infty.mp hu n).contDiffAt (x := y)
  have hvn := (contDiff_infty.mp hv n).contDiffAt (x := y)
  have hT1n : ContDiffAt ℝ n T1 y := (hΓn.mul hΦn).mul hΓn
  have hT2n : ContDiffAt ℝ n T2 y := (hΦn.mul hvn).mul hun
  have huJet : iteratedDeriv (n + 2) u y =
      -iteratedDeriv n T1 y + β * iteratedDeriv n T2 y := by
    rw [higher_deriv, huODE,
      iteratedDeriv_fun_add hT1n.neg (contDiffAt_const.mul hT2n),
      iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field]
  have hΓJet : iteratedDeriv (n + 2) Γ y = 2 * iteratedDeriv n T3 y := by
    rw [higher_deriv, hΓODE, iteratedDeriv_const_mul_field]
  have hbetaT2 : |β * iteratedDeriv n T2 y| ≤ 4 * R := by
    rw [abs_mul, abs_of_nonneg hβ.1]
    exact mul_le_mul hβ.2 hT2 (abs_nonneg _) (by norm_num)
  have huBound : |iteratedDeriv (n + 2) u y| ≤ 5 * R := by
    rw [huJet]
    have htriangle := abs_add_le (-iteratedDeriv n T1 y) (β * iteratedDeriv n T2 y)
    rw [abs_neg] at htriangle
    linarith only [htriangle, hT1, hbetaT2]
  have hΓBound : |iteratedDeriv (n + 2) Γ y| ≤ 2 * R := by
    rw [hΓJet, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hT3 (by norm_num)
  change |iteratedDeriv (n + 2) u y| + |iteratedDeriv (n + 2) Γ y| ≤ _
  dsimp only [R] at huBound hΓBound
  nlinarith only [huBound, hΓBound]

/-- Common order0/1 right bounds imply all-order right exponential bounds
at the SAME positive rate, uniformly before the family index and point. -/
theorem exists_uniform_iterated_right_bound
    (I : Type*) (β : I → ℝ) (Φ Γ : I → ℝ → ℝ)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 4)
    (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i))
    (hode : ∀ i, ∀ y : ℝ,
      deriv (deriv (Φ i)) y = Γ i y ^ 2 * Φ i y + β i * Φ i y * (Φ i y ^ 2 - 1) ∧
      deriv (deriv (Γ i)) y = 2 * Γ i y * Φ i y ^ 2)
    (c C0 : ℝ) (hc : 0 < c) (hC0 : 0 < C0)
    (hbase : ∀ i, ∀ y ≥ 1,
      |1 - Φ i y| + |deriv (fun t => 1 - Φ i t) y| +
        |Γ i y| + |deriv (Γ i) y| ≤ C0 * Real.exp (-c * y)) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ 1,
      |iteratedDeriv k (fun t => 1 - Φ i t) y| + |iteratedDeriv k (Γ i) y| ≤
        C * Real.exp (-c * y) := by
  have hweight (y : ℝ) (hy : 1 ≤ y) :
      0 ≤ Real.exp (-c * y) ∧ Real.exp (-c * y) ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by linarith only [hy])
  have hbaseJets (i : I) (y : ℝ) (hy : 1 ≤ y) (j : ℕ) (hj : j ≤ 1) :
      |iteratedDeriv j (fun t => 1 - Φ i t) y| + |iteratedDeriv j (Γ i) y| ≤
        C0 * Real.exp (-c * y) := by
    have hh := hbase i y hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [iteratedDeriv_zero, iteratedDeriv_zero]
      linarith only [hh, abs_nonneg (deriv (fun t => 1 - Φ i t) y),
        abs_nonneg (deriv (Γ i) y)]
    · rw [iteratedDeriv_one, iteratedDeriv_one]
      linarith only [hh, abs_nonneg (1 - Φ i y), abs_nonneg (Γ i y)]
  have hsmall (k : ℕ) (hk : k ≤ 1) : ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ y ≥ 1,
      ∀ j ≤ k, |iteratedDeriv j (fun t => 1 - Φ i t) y| + |iteratedDeriv j (Γ i) y| ≤
        A * Real.exp (-c * y) := by
    exact ⟨C0, hC0, fun i y hy j hj => hbaseJets i y hy j (hj.trans hk)⟩
  have hstrong : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ y ≥ 1,
      ∀ j ≤ k, |iteratedDeriv j (fun t => 1 - Φ i t) y| + |iteratedDeriv j (Γ i) y| ≤
        A * Real.exp (-c * y) := by
    intro k
    induction k with
    | zero => exact hsmall 0 (by omega)
    | succ k ih =>
      cases k with
      | zero => exact hsmall 1 le_rfl
      | succ n =>
        obtain ⟨A, hA, hbound⟩ := ih
        let L : ℝ := 7 * (4 : ℝ) ^ n * (A + 2) ^ 2 * A
        let K : ℝ := A + L + 1
        have hL : 0 ≤ L := by dsimp only [L]; positivity
        have hK : 0 < K := by dsimp only [K]; positivity
        have hAK : A ≤ K := by dsimp only [K]; linarith only [hL]
        have hLK : L ≤ K := by dsimp only [K]; linarith only [hA]
        refine ⟨K, hK, ?_⟩
        intro i y hy j hj
        obtain ⟨hE, hEone⟩ := hweight y hy
        by_cases hjold : j ≤ n + 1
        · exact (hbound i y hy j hjold).trans (mul_le_mul_of_nonneg_right hAK hE)
        · have hjnew : j = n + 2 := by omega
          subst j
          have hnext := next_order_bound (n := n) (β := β i) (Φ := Φ i) (Γ := Γ i)
            (y := y) (E := Real.exp (-c * y)) (A := A)
            (hβ i) (hΦ i) (hΓ i) (hode i) hE hEone hA.le
            (fun l hl => hbound i y hy l (hl.trans (Nat.le_succ n)))
          change |iteratedDeriv (n + 2) (fun t => 1 - Φ i t) y| +
            |iteratedDeriv (n + 2) (Γ i) y| ≤ L * Real.exp (-c * y) at hnext
          exact hnext.trans (mul_le_mul_of_nonneg_right hLK hE)
  intro k
  obtain ⟨C, hC, h⟩ := hstrong k
  exact ⟨C, hC, fun i y hy => h i y hy k le_rfl⟩

end GiantVortex.InterfaceAllOrderRight

end
