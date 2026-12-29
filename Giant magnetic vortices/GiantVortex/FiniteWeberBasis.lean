module

public import GiantVortex.PrivateScalarFiniteContinuation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
open Set
namespace GiantVortex.FiniteWeberBasis

/-- Two genuine scalar ODE jets have zero Wronskian derivative. -/
theorem wronskian_hasDerivWithinAt_zero {s : Set ℝ} {x : ℝ}
    {V d dp g gp : ℝ → ℝ}
    (hd : HasDerivWithinAt d (dp x) s x)
    (hdp : HasDerivWithinAt dp (V x * d x) s x)
    (hg : HasDerivWithinAt g (gp x) s x)
    (hgp : HasDerivWithinAt gp (V x * g x) s x) :
    HasDerivWithinAt (fun t => d t * gp t - dp t * g t) 0 s x := by
  convert (hd.fun_mul hgp).fun_sub (hdp.fun_mul hg) using 1
  ring

/-- Wronskian constancy uses only genuine within-interval ODE jets. -/
theorem wronskian_eq_on_Icc {a b : ℝ} (hab : a < b)
    (V d dp g gp : ℝ → ℝ)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt d (dp x) (Icc a b) x)
    (hdp : ∀ x ∈ Icc a b, HasDerivWithinAt dp (V x * d x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (gp x) (Icc a b) x)
    (hgp : ∀ x ∈ Icc a b, HasDerivWithinAt gp (V x * g x) (Icc a b) x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    d x * gp x - dp x * g x = d y * gp y - dp y * g y := by
  have hzero : ∀ z ∈ Icc a b,
      HasDerivWithinAt (fun t => d t * gp t - dp t * g t) 0 (Icc a b) z :=
    fun z hz => wronskian_hasDerivWithinAt_zero (hd z hz) (hdp z hz) (hg z hz) (hgp z hz)
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun z hz => (hzero z hz).differentiableWithinAt)
    (fun z hz => by
      simpa using (hzero z hz).hasFDerivWithinAt.fderivWithin
        ((uniqueDiffOn_Icc hab) z hz)) hx hy

/-- Unit Wronskian inverts the initial position/velocity matrix. -/
theorem initial_reconstruction {d dp g gp F Fp : ℝ}
    (hW : d * gp - dp * g = 1) :
    F = (F * gp - Fp * g) * d + (d * Fp - dp * F) * g ∧
    Fp = (F * gp - Fp * g) * dp + (d * Fp - dp * F) * gp := by
  constructor <;> nlinarith [congrArg (fun z => F * z) hW, congrArg (fun z => Fp * z) hW]

/-- Every solution has unique position-only coefficients in a unit-Wronskian pair.
The left endpoint derivative used for uniqueness is a genuine within derivative. -/
theorem existsUnique_coefficients_of_jets {a b : ℝ} (hab : a < b)
    (V d dp g gp F Fp : ℝ → ℝ) (hV : ContinuousOn V (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt d (dp x) (Icc a b) x)
    (hdp : ∀ x ∈ Icc a b, HasDerivWithinAt dp (V x * d x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (gp x) (Icc a b) x)
    (hgp : ∀ x ∈ Icc a b, HasDerivWithinAt gp (V x * g x) (Icc a b) x)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (Fp x) (Icc a b) x)
    (hFp : ∀ x ∈ Icc a b, HasDerivWithinAt Fp (V x * F x) (Icc a b) x)
    (hW : d a * gp a - dp a * g a = 1) :
    ∃! A : ℝ × ℝ, EqOn F (fun x => A.1 * d x + A.2 * g x) (Icc a b) := by
  let A := F a * gp a - Fp a * g a
  let B := d a * Fp a - dp a * F a
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hinit : F a = A * d a + B * g a ∧ Fp a = A * dp a + B * gp a :=
    initial_reconstruction hW
  have hcomb : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => A * d t + B * g t)
      (A * dp x + B * gp x) (Icc a b) x :=
    fun x hx => ((hd x hx).const_mul A).fun_add ((hg x hx).const_mul B)
  have hcombp : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => A * dp t + B * gp t)
      (V x * (A * d x + B * g x)) (Icc a b) x := by
    intro x hx
    convert ((hdp x hx).const_mul A).fun_add ((hgp x hx).const_mul B) using 1
    ring
  have hsol := PrivateScalarFiniteContinuation.scale_unique_on_Icc (A := 1) V F Fp
    (fun t => A * d t + B * g t) (fun t => A * dp t + B * gp t)
    hV hF hFp hcomb hcombp (by simpa using hinit.1) (by simpa using hinit.2)
  refine ⟨(A, B), (fun x hx => by simpa using (hsol x hx).1), ?_⟩
  intro C hC
  have hpos := hC ha
  have hvel : Fp a = C.1 * dp a + C.2 * gp a :=
    ((uniqueDiffOn_Icc hab) a ha).eq_deriv _ (hF a ha)
      ((((hd a ha).const_mul C.1).fun_add ((hg a ha).const_mul C.2)).congr_of_mem
        (fun x hx => hC hx) ha)
  apply Prod.ext
  · change C.1 = F a * gp a - Fp a * g a
    calc
      C.1 = C.1 * (d a * gp a - dp a * g a) := by rw [hW]; ring
      _ = F a * gp a - Fp a * g a := by rw [hpos, hvel]; ring
  · change C.2 = d a * Fp a - dp a * F a
    calc
      C.2 = C.2 * (d a * gp a - dp a * g a) := by rw [hW]; ring
      _ = d a * Fp a - dp a * F a := by rw [hpos, hvel]; ring

/-- On a set with unique derivatives, a C² scalar ODE supplies its actual jets. -/
theorem ode_jets_of_contDiffOn {s : Set ℝ} {V F : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (hF : ContDiffOn ℝ 2 F s)
    (hODE : ∀ x ∈ s, derivWithin (derivWithin F s) s x = V x * F x) :
    (∀ x ∈ s, HasDerivWithinAt F (derivWithin F s x) s x) ∧
    (∀ x ∈ s, HasDerivWithinAt (derivWithin F s) (V x * F x) s x) := by
  have hdiff : DifferentiableOn ℝ F s := hF.differentiableOn (by norm_num)
  have hdiffp : DifferentiableOn ℝ (derivWithin F s) s :=
    (hF.derivWithin hs (m := 1) (by norm_num)).differentiableOn (by norm_num)
  exact ⟨fun x hx => (hdiff x hx).hasDerivWithinAt,
    fun x hx => (hdiffp x hx).hasDerivWithinAt.congr_deriv (hODE x hx)⟩

/-- Finite-interval basis theorem for arbitrary C² solutions of a continuous ODE. -/
theorem existsUnique_coefficients {a b : ℝ} (hab : a < b)
    (V d g F : ℝ → ℝ) (hV : ContinuousOn V (Icc a b))
    (hd : ContDiffOn ℝ 2 d (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hF : ContDiffOn ℝ 2 F (Icc a b))
    (hdODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin d (Icc a b)) (Icc a b) x = V x * d x)
    (hgODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) x = V x * g x)
    (hFODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin F (Icc a b)) (Icc a b) x = V x * F x)
    (hW : d a * derivWithin g (Icc a b) a - derivWithin d (Icc a b) a * g a = 1) :
    ∃! A : ℝ × ℝ, EqOn F (fun x => A.1 * d x + A.2 * g x) (Icc a b) := by
  obtain ⟨hdj, hdpj⟩ := ode_jets_of_contDiffOn (uniqueDiffOn_Icc hab) hd hdODE
  obtain ⟨hgj, hgpj⟩ := ode_jets_of_contDiffOn (uniqueDiffOn_Icc hab) hg hgODE
  obtain ⟨hFj, hFpj⟩ := ode_jets_of_contDiffOn (uniqueDiffOn_Icc hab) hF hFODE
  exact existsUnique_coefficients_of_jets hab V d (derivWithin d (Icc a b))
    g (derivWithin g (Icc a b)) F (derivWithin F (Icc a b)) hV hdj hdpj hgj hgpj hFj hFpj hW

/-- C² solutions of the same finite-interval scalar ODE have constant Wronskian. -/
theorem wronskian_eq_on_Icc_of_contDiffOn {a b : ℝ} (hab : a < b)
    (V d g : ℝ → ℝ)
    (hd : ContDiffOn ℝ 2 d (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hdODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin d (Icc a b)) (Icc a b) x = V x * d x)
    (hgODE : ∀ x ∈ Icc a b,
      derivWithin (derivWithin g (Icc a b)) (Icc a b) x = V x * g x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    d x * derivWithin g (Icc a b) x - derivWithin d (Icc a b) x * g x =
      d y * derivWithin g (Icc a b) y - derivWithin d (Icc a b) y * g y := by
  obtain ⟨hdj, hdpj⟩ := ode_jets_of_contDiffOn (uniqueDiffOn_Icc hab) hd hdODE
  obtain ⟨hgj, hgpj⟩ := ode_jets_of_contDiffOn (uniqueDiffOn_Icc hab) hg hgODE
  exact wronskian_eq_on_Icc hab V d (derivWithin d (Icc a b))
    g (derivWithin g (Icc a b)) hdj hdpj hgj hgpj hx hy

end GiantVortex.FiniteWeberBasis
end
