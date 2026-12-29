module

public import GiantVortex.CoarseLPScalarVOC
public import GiantVortex.RightTailWeightedStable
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary scalar right-tail helpers. These concern an explicitly supplied
classical scalar equation and envelopes. They do not certify any interface
asymptotic statement. -/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailScalarBootstrap

/-- The actual unstable coordinate of a C2 scalar solution satisfies the
absolute-convergent terminal formula. Its boundedness follows from the
supplied coarse envelope for the solution and its first derivative. -/
theorem terminal_formula_of_coarse_bound {x f : ℝ → ℝ} {Y mu a C gamma M : ℝ}
    (hY : 0 ≤ Y) (hmu : 0 < mu) (ha : 0 < a) (hC : 0 ≤ C)
    (hgamma : 0 < gamma) (hM : 0 ≤ M) (hx : ContDiff ℝ 2 x)
    (hf : ContinuousOn f (Ici Y))
    (hbase : ∀ y ≥ Y, |x y| + |deriv x y| ≤ C * Real.exp (-a * y))
    (hforce : ∀ y ≥ Y, |f y| ≤ M * Real.exp (-gamma * y))
    (hode : ∀ y > Y, deriv (deriv x) y = mu ^ 2 * x y + f y)
    (y : ℝ) (hy : Y ≤ y) :
    IntegrableOn (fun s : ℝ => Real.exp (-mu * (s - y)) * f s) (Ici y) ∧
    deriv x y + mu * x y =
      -(∫ s : ℝ in Ici y, Real.exp (-mu * (s - y)) * f s) ∧
    |deriv x y + mu * x y| ≤ M * Real.exp (-gamma * y) / (mu + gamma) := by
  let z : ℝ → ℝ := fun t => deriv x t + mu * x t
  have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hzcont : ContinuousOn z (Ici Y) :=
    (hx.continuous_deriv (by norm_num)).continuousOn.add
      (hx.continuous.continuousOn.const_mul mu)
  have hzder (t : ℝ) (ht : Y < t) : HasDerivAt z (mu * z t + f t) t := by
    have hd := (hx.differentiable_deriv_two t).hasDerivAt.add
      ((hxd t).hasDerivAt.const_mul mu)
    convert hd using 1
    rw [hode t ht]
    dsimp only [z]
    ring
  have hzbound (t : ℝ) (ht : t ∈ Ici Y) : |z t| ≤ (1 + mu) * C := by
    have ht0 : 0 ≤ t := hY.trans ht
    have he : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha]) ht0)
    have hb : |x t| + |deriv x t| ≤ C :=
      (hbase t ht).trans ((mul_le_mul_of_nonneg_left he hC).trans_eq (mul_one C))
    have hz : |z t| ≤ |deriv x t| + mu * |x t| := by
      simpa only [z, abs_mul, abs_of_pos hmu] using abs_add_le (deriv x t) (mu * x t)
    nlinarith only [hz, hb, abs_nonneg (x t), abs_nonneg (deriv x t), hmu]
  have hv := CoarseLPScalarVOC.unstable_variation_of_constants hmu hgamma hM
    (mul_nonneg (by linarith only [hmu]) hC) hzcont hf hforce hzbound hzder y hy
  have hb := (CoarseLPScalar.unstable_response_bounds hmu hgamma hM hf hforce y hy).2
  refine ⟨hv.1, hv.2, ?_⟩
  change |z y| ≤ _
  rw [hv.2]
  exact hb

/-- Transfer a stronger exponential rate to a weaker one on the nonnegative ray. -/
theorem exp_neg_mul_le_of_le {a b y : ℝ} (hab : a ≤ b) (hy : 0 ≤ y) :
    Real.exp (-b * y) ≤ Real.exp (-a * y) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hy)

/-- The perturbative scalar forcing has the rate supplied by either summand.
This is a pointwise envelope consequence, not an assumed bootstrap step. -/
theorem forcing_bound {x q r : ℝ → ℝ} {a c sigma gamma C Q R y : ℝ}
    (hy : 0 ≤ y) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hgamma : gamma ≤ a + c) (hgamma_sigma : gamma ≤ sigma)
    (hx : |x y| ≤ C * Real.exp (-a * y))
    (hq : |q y| ≤ Q * Real.exp (-c * y))
    (hr : |r y| ≤ R * Real.exp (-sigma * y)) :
    |q y * x y + r y| ≤ (Q * C + R) * Real.exp (-gamma * y) := by
  have hp : |q y| * |x y| ≤
      (Q * Real.exp (-c * y)) * (C * Real.exp (-a * y)) :=
    mul_le_mul hq hx (abs_nonneg _) (mul_nonneg hQ (Real.exp_pos _).le)
  have heq : (Q * Real.exp (-c * y)) * (C * Real.exp (-a * y)) =
      (Q * C) * Real.exp (-(a + c) * y) := by
    rw [show -(a + c) * y = -c * y + -a * y by ring, Real.exp_add]
    ring
  rw [heq] at hp
  calc
    |q y * x y + r y| ≤ |q y| * |x y| + |r y| := by
      simpa only [abs_mul] using abs_add_le (q y * x y) (r y)
    _ ≤ (Q * C) * Real.exp (-(a + c) * y) + R * Real.exp (-sigma * y) :=
      add_le_add hp hr
    _ ≤ (Q * C) * Real.exp (-gamma * y) + R * Real.exp (-gamma * y) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hgamma hy) (mul_nonneg hQ hC))
        (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hgamma_sigma hy) hR)
    _ = _ := by ring

/-- The solution itself is recovered from its actual unstable coordinate by
an initial-value convolution at the original cutoff. -/
theorem finite_formula {x : ℝ → ℝ} {Y mu y : ℝ}
    (hx : ContDiff ℝ 2 x) (hy : Y ≤ y) :
    IntervalIntegrable (fun s => Real.exp (-mu * (y - s)) *
      (deriv x s + mu * x s)) volume Y y ∧
    x y = Real.exp (-mu * (y - Y)) * x Y +
      ∫ s in Y..y, Real.exp (-mu * (y - s)) * (deriv x s + mu * x s) := by
  have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hz : ContinuousOn (fun s => deriv x s + mu * x s) (Ici Y) :=
    (hx.continuous_deriv (by norm_num)).continuousOn.add
      (hx.continuous.continuousOn.const_mul mu)
  have hd (t : ℝ) (_ht : Y < t) :
      HasDerivAt x (-mu * x t + (deriv x t + mu * x t)) t := by
    convert (hxd t).hasDerivAt using 1
    ring
  exact CoarseLPScalarVOC.finite_variation_of_constants hy hx.continuous.continuousOn hz hd

/-- The finite improvement schedule used on a family with a common mass margin. -/
@[expose] noncomputable def bootstrapRate (c epsilon mu : ℝ) (n : ℕ) : ℝ :=
  min (mu - epsilon) (c + (n : ℝ) * c / 2)

private theorem bootstrapRate_pos {c epsilon mu : ℝ} (hc : 0 < c)
    (he : epsilon < mu) (n : ℕ) : 0 < bootstrapRate c epsilon mu n := by
  unfold bootstrapRate
  apply lt_min (sub_pos.mpr he)
  have hn : 0 ≤ (n : ℝ) * c / 2 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hc.le) (by norm_num)
  linarith only [hc, hn]

private theorem bootstrapRate_le_cap (c epsilon mu : ℝ) (n : ℕ) :
    bootstrapRate c epsilon mu n ≤ mu - epsilon := min_le_left _ _

private theorem bootstrapRate_succ_le {c epsilon mu : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    bootstrapRate c epsilon mu (n + 1) ≤ bootstrapRate c epsilon mu n + c / 2 := by
  unfold bootstrapRate
  rcases le_total (mu - epsilon) (c + (n : ℝ) * c / 2) with h | h
  · rw [min_eq_left h]
    have hb := min_le_left (mu - epsilon) (c + ((n + 1 : ℕ) : ℝ) * c / 2)
    linarith only [hb, hc]
  · rw [min_eq_right h]
    have hb := min_le_right (mu - epsilon) (c + ((n + 1 : ℕ) : ℝ) * c / 2)
    rw [Nat.cast_add, Nat.cast_one] at hb ⊢
    linarith only [hb]

/-- A single finite stage reaches the common mass cap for every bounded mass.
The stage count is independent of the family index. -/
theorem exists_uniform_bootstrap_stage {c epsilon upper : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ mu : ℝ, mu ≤ upper →
      bootstrapRate c epsilon mu N = mu - epsilon := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (upper - epsilon) / c)
  have hNc : 2 * (upper - epsilon) ≤ (N : ℝ) * c := (div_le_iff₀ hc).mp hN
  refine ⟨N, fun mu hmu => ?_⟩
  unfold bootstrapRate
  apply min_eq_left
  linarith only [hNc, hmu, hc]

/-- A positive forcing gap improves both first jets. The displayed amplitude
uses only common mass bounds and a separated mass-to-target gap. -/
theorem strict_improvement_bound {x f : ℝ → ℝ}
    {Y mu a C gamma M target epsilon lower upper : ℝ}
    (hY : 0 ≤ Y) (hlower : 0 < lower) (hlmu : lower ≤ mu) (hmuupper : mu ≤ upper)
    (ha : 0 < a) (hC : 0 ≤ C) (hgamma : target < gamma) (hM : 0 ≤ M)
    (htarget : 0 < target) (hepsilon : 0 < epsilon) (hgap : epsilon ≤ mu - target)
    (hx : ContDiff ℝ 2 x) (hf : ContinuousOn f (Ici Y))
    (hbase : ∀ y ≥ Y, |x y| + |deriv x y| ≤ C * Real.exp (-a * y))
    (hforce : ∀ y ≥ Y, |f y| ≤ M * Real.exp (-gamma * y))
    (hode : ∀ y > Y, deriv (deriv x) y = mu ^ 2 * x y + f y) :
    ∀ y ≥ Y, |x y| + |deriv x y| ≤
      ((1 + upper) * (C * Real.exp (upper * Y) + (M / lower) / epsilon) + M / lower) *
        Real.exp (-target * y) := by
  have hmu : 0 < mu := hlower.trans_le hlmu
  have hgamma0 : 0 < gamma := htarget.trans hgamma
  have htmu : target < mu := by linarith only [hgap, hepsilon]
  let z : ℝ → ℝ := fun t => deriv x t + mu * x t
  let Z : ℝ := M / lower
  let X : ℝ := C * Real.exp (upper * Y) + Z / epsilon
  have hZ : 0 ≤ Z := div_nonneg hM hlower.le
  have hX : 0 ≤ X := add_nonneg (mul_nonneg hC (Real.exp_pos _).le)
    (div_nonneg hZ hepsilon.le)
  have hzcont : ContinuousOn z (Ici Y) :=
    (hx.continuous_deriv (by norm_num)).continuousOn.add
      (hx.continuous.continuousOn.const_mul mu)
  have hzbound (t : ℝ) (ht : t ∈ Ici Y) : |z t| ≤ Z * Real.exp (-gamma * t) := by
    have hb := (terminal_formula_of_coarse_bound hY hmu ha hC hgamma0 hM hx hf hbase hforce hode t ht).2.2
    have hden : lower ≤ mu + gamma := by linarith only [hlmu, hgamma0]
    have hr : M / (mu + gamma) ≤ M / lower :=
      div_le_div_of_nonneg_left hM hlower hden
    calc
      |z t| ≤ M * Real.exp (-gamma * t) / (mu + gamma) := hb
      _ = (M / (mu + gamma)) * Real.exp (-gamma * t) := by ring
      _ ≤ Z * Real.exp (-gamma * t) :=
        mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
  have hinit : |x Y| ≤ C := by
    have hb := hbase Y le_rfl
    have he : Real.exp (-a * Y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha]) hY)
    have hm := mul_le_mul_of_nonneg_left he hC
    nlinarith only [hb, hm, abs_nonneg (deriv x Y)]
  intro y hy
  have hy0 : 0 ≤ y := hY.trans hy
  have hs := RightTailScalar.weighted_stable_response_bound htmu hgamma hZ hzcont hzbound y hy
  have hexp : Real.exp (-(gamma - target) * Y) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_pos.mpr hgamma).le) hY)
  have hquot : Z * Real.exp (-(gamma - target) * Y) / (mu - target) ≤ Z / epsilon := by
    calc
      _ ≤ Z / (mu - target) :=
        div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hexp hZ).trans_eq (mul_one Z)) (sub_pos.mpr htmu).le
      _ ≤ Z / epsilon := div_le_div_of_nonneg_left hZ hepsilon hgap
  have hstable : |∫ s in Y..y, Real.exp (-mu * (y - s)) * z s| ≤
      (Z / epsilon) * Real.exp (-target * y) :=
    hs.trans (mul_le_mul_of_nonneg_right hquot (Real.exp_pos _).le)
  have hehom : Real.exp (-mu * (y - Y)) ≤
      Real.exp (upper * Y) * Real.exp (-target * y) := by
    rw [show -mu * (y - Y) = mu * Y + -mu * y by ring, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmuupper hY))
      (exp_neg_mul_le_of_le htmu.le hy0) (Real.exp_pos _).le (Real.exp_pos _).le
  have hhom : |Real.exp (-mu * (y - Y)) * x Y| ≤
      (C * Real.exp (upper * Y)) * Real.exp (-target * y) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-mu * (y - Y)) * C :=
        mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le
      _ ≤ (Real.exp (upper * Y) * Real.exp (-target * y)) * C :=
        mul_le_mul_of_nonneg_right hehom hC
      _ = _ := by ring
  have hxb : |x y| ≤ X * Real.exp (-target * y) := by
    have hv := (finite_formula (mu := mu) hx hy).2
    rw [hv]
    exact (abs_add_le _ _).trans ((add_le_add hhom hstable).trans_eq (by dsimp only [X];ring))
  have hzb : |z y| ≤ Z * Real.exp (-target * y) :=
    (hzbound y hy).trans (mul_le_mul_of_nonneg_left
      (exp_neg_mul_le_of_le hgamma.le hy0) hZ)
  have hdb : |deriv x y| ≤ (Z + mu * X) * Real.exp (-target * y) := by
    have heq : deriv x y = z y - mu * x y := by dsimp only [z];ring
    rw [heq]
    calc
      _ ≤ |z y| + mu * |x y| := by
        simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos hmu] using
          abs_add_le (z y) (-(mu * x y))
      _ ≤ Z * Real.exp (-target * y) + mu * (X * Real.exp (-target * y)) :=
        add_le_add hzb (mul_le_mul_of_nonneg_left hxb hmu.le)
      _ = _ := by ring
  have hresult := add_le_add hxb hdb
  have hmass : mu * X ≤ upper * X := mul_le_mul_of_nonneg_right hmuupper hX
  change |x y| + |deriv x y| ≤ ((1 + upper) * X + Z) * Real.exp (-target * y)
  calc
    _ ≤ X * Real.exp (-target * y) + (Z + mu * X) * Real.exp (-target * y) := hresult
    _ ≤ X * Real.exp (-target * y) + (Z + upper * X) * Real.exp (-target * y) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (add_le_add (le_refl Z) hmass) (Real.exp_pos _).le)
    _ = _ := by ring

/-- A finite uniform bootstrap reaches every mass minus the common positive
margin. The forcing and equation are the actual perturbative scalar data. -/
theorem exists_uniform_almost_sharp_bound {I : Type*}
    (mu sigma : I → ℝ) (x q r : I → ℝ → ℝ)
    {Y c epsilon lower upper C0 Q R : ℝ}
    (hY : 0 ≤ Y) (hc : 0 < c) (hepsilon : 0 < epsilon) (heplower : epsilon < lower)
    (hmu : ∀ i, lower ≤ mu i ∧ mu i ≤ upper) (hsigma : ∀ i, mu i < sigma i)
    (hC0 : 0 ≤ C0) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hx : ∀ i, ContDiff ℝ 2 (x i))
    (hq : ∀ i, ContinuousOn (q i) (Ici Y))
    (hr : ∀ i, ContinuousOn (r i) (Ici Y))
    (hbase : ∀ i, ∀ y ≥ Y,
      |x i y| + |deriv (x i) y| ≤ C0 * Real.exp (-c * y))
    (hqbound : ∀ i, ∀ y ≥ Y, |q i y| ≤ Q * Real.exp (-c * y))
    (hrbound : ∀ i, ∀ y ≥ Y, |r i y| ≤ R * Real.exp (-sigma i * y))
    (hode : ∀ i, ∀ y > Y,
      deriv (deriv (x i)) y = mu i ^ 2 * x i y + q i y * x i y + r i y) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |x i y| + |deriv (x i) y| ≤ C * Real.exp (-(mu i - epsilon) * y) := by
  have hlower : 0 < lower := hepsilon.trans heplower
  have hiter : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ≥ Y,
      |x i y| + |deriv (x i) y| ≤ C * Real.exp (-bootstrapRate c epsilon (mu i) n * y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨C0, hC0, ?_⟩
      intro i y hy
      have he : bootstrapRate c epsilon (mu i) 0 ≤ c := by
        unfold bootstrapRate
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        exact min_le_right _ _
      exact (hbase i y hy).trans (mul_le_mul_of_nonneg_left
        (exp_neg_mul_le_of_le he (hY.trans hy)) hC0)
    | succ n ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      let M : ℝ := Q * C + R
      have hM : 0 ≤ M := add_nonneg (mul_nonneg hQ hC) hR
      let Cnext : ℝ := (1 + |upper|) *
        (C * Real.exp (|upper| * Y) + (M / lower) / epsilon) + M / lower
      have hCnext : 0 ≤ Cnext := by dsimp only [Cnext];positivity
      refine ⟨Cnext, hCnext, ?_⟩
      intro i y hy
      let a : ℝ := bootstrapRate c epsilon (mu i) n
      let target : ℝ := bootstrapRate c epsilon (mu i) (n + 1)
      let gamma : ℝ := (target + min (a + c) (sigma i)) / 2
      have hepmu : epsilon < mu i := heplower.trans_le (hmu i).1
      have ha : 0 < a := bootstrapRate_pos hc hepmu n
      have htarget : 0 < target := bootstrapRate_pos hc hepmu (n + 1)
      have hstep : target ≤ a + c / 2 := bootstrapRate_succ_le hc.le n
      have hcap : target ≤ mu i - epsilon := bootstrapRate_le_cap c epsilon (mu i) (n + 1)
      have hgap : epsilon ≤ mu i - target := by linarith only [hcap]
      have hlt : target < min (a + c) (sigma i) := by
        apply lt_min
        · linarith only [hstep, hc]
        · linarith only [hcap, hepsilon, hsigma i]
      have hgamma : target < gamma := by dsimp only [gamma];linarith only [hlt]
      have hgamma_le : gamma ≤ min (a + c) (sigma i) := by
        dsimp only [gamma]
        linarith only [hlt]
      have hf : ContinuousOn (fun t => q i t * x i t + r i t) (Ici Y) :=
        ((hq i).mul (hx i).continuous.continuousOn).add (hr i)
      have hforce (t : ℝ) (ht : Y ≤ t) :
          |q i t * x i t + r i t| ≤ M * Real.exp (-gamma * t) := by
        have hxb : |x i t| ≤ C * Real.exp (-a * t) :=
          (le_add_of_nonneg_right (abs_nonneg (deriv (x i) t))).trans (hbound i t ht)
        exact forcing_bound (hY.trans ht) hC hQ hR
          (hgamma_le.trans (min_le_left _ _)) (hgamma_le.trans (min_le_right _ _))
          hxb (hqbound i t ht) (hrbound i t ht)
      have hscalar := strict_improvement_bound hY hlower (hmu i).1
        ((hmu i).2.trans (le_abs_self upper)) ha hC hgamma hM htarget hepsilon hgap
        (hx i) hf (hbound i) hforce
        (fun t ht => by rw [hode i t ht];ring) y hy
      exact hscalar
  obtain ⟨N, hN⟩ := exists_uniform_bootstrap_stage (epsilon := epsilon) (upper := upper) hc
  obtain ⟨C, hC, hbound⟩ := hiter N
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  intro i y hy
  have hb := hbound i y hy
  rw [hN (mu i) (hmu i).2] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- In the zero-forcing case no forced spectral gap or forcing exponent is
an input: an arbitrary auxiliary exponent is discharged inside the proof. -/
theorem exists_uniform_almost_sharp_bound_homogeneous {I : Type*}
    (mu : I → ℝ) (x q : I → ℝ → ℝ)
    {Y c epsilon lower upper C0 Q : ℝ}
    (hY : 0 ≤ Y) (hc : 0 < c) (hepsilon : 0 < epsilon) (heplower : epsilon < lower)
    (hmu : ∀ i, lower ≤ mu i ∧ mu i ≤ upper)
    (hC0 : 0 ≤ C0) (hQ : 0 ≤ Q)
    (hx : ∀ i, ContDiff ℝ 2 (x i)) (hq : ∀ i, ContinuousOn (q i) (Ici Y))
    (hbase : ∀ i, ∀ y ≥ Y,
      |x i y| + |deriv (x i) y| ≤ C0 * Real.exp (-c * y))
    (hqbound : ∀ i, ∀ y ≥ Y, |q i y| ≤ Q * Real.exp (-c * y))
    (hode : ∀ i, ∀ y > Y,
      deriv (deriv (x i)) y = mu i ^ 2 * x i y + q i y * x i y) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ Y,
      |x i y| + |deriv (x i) y| ≤ C * Real.exp (-(mu i - epsilon) * y) := by
  apply exists_uniform_almost_sharp_bound mu (fun i => mu i + 1) x q (fun _ _ => 0)
    hY hc hepsilon heplower hmu (fun i => by linarith) hC0 hQ (le_refl 0) hx hq
    (fun _ => continuousOn_const) hbase hqbound
  · intro i y _hy
    simp only [abs_zero, zero_mul, le_refl]
  · intro i y hy
    simpa only [add_zero] using hode i y hy

end GiantVortex.RightTailScalarBootstrap

end
