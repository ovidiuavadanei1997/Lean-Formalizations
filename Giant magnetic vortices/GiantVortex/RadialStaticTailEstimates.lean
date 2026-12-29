module

public import GiantVortex.RadialStaticComparison
public import GiantVortex.RadialStaticFlux
public import GiantVortex.RadialStaticMagnetic
import GiantVortex.RadialScalarMonotonicityOfMinimum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! From the magnetic tail to an exponential bound for the actual scalar
deficit and the right hand side of the radial scalar equation. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialStatic

private theorem forcing_estimate {q u a x C n : ℝ}
    (hu : 1 ≤ u) (hx : 0 ≤ x) (hx1 : x ≤ 1) (ha : |a| ≤ C * Real.exp (-q * u)) :
    |n^2 / u^2 * a^2 * x| ≤ n^2 * C^2 * Real.exp (-(q+q) * u) := by
  have ha2 := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ha)).mpr ha
  rw [sq_abs, mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -q * u + -q * u = -(q+q) * u by ring] at ha2
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ n^2 / u^2 * a^2 := mul_le_of_le_one_right (by positivity) hx1
    _ ≤ n^2 * (C^2 * Real.exp (-(q+q)*u)) :=
      mul_le_mul (div_le_self (sq_nonneg _) (one_le_pow₀ hu)) ha2 (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

private theorem scalar_inequality {x b q d e u F : ℝ}
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) (hb : 0 < b) (hq : q^2 ≤ b / 4)
    (he : e + u⁻¹ * d = F + b * x * (x^2 - 1)) :
    -F ≤ -e + u⁻¹ * (-d) - q^2 * (1 - x) := by
  have hcoef : q^2 ≤ b * x * (1+x) := by
    have hm : 1 / 4 ≤ x * (1+x) := by nlinarith only [hx, sq_nonneg x]
    rw [mul_assoc]
    exact hq.trans (by linarith only [mul_le_mul_of_nonneg_left hm hb.le])
  linarith only [he, mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hx1)]

private theorem scalar_rhs {x β q u A B F : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hb : 0 < β) (hu : 0 ≤ u) (hq : 0 < q)
    (hA : 0 ≤ A) (hf : |F| ≤ A * Real.exp (-(q + q) * u))
    (hdef : 1 - x ≤ B * Real.exp (-q * u)) :
    |F + β * x * (x^2 - 1)| ≤ (A + 2 * β * B) * Real.exp (-q * u) := by
  have he : Real.exp (-(q + q) * u) ≤ Real.exp (-q * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hq]) hu)
  have hc : β * x * (1 + x) ≤ 2 * β := by
    rw [mul_assoc, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hx, hx1, mul_nonneg hx (sub_nonneg.mpr hx1)]) hb.le
  rw [add_mul, mul_assoc (2 * β)]
  refine (abs_add_le _ _).trans
    (add_le_add (hf.trans (mul_le_mul_of_nonneg_left he hA)) ?_)
  rw [show β * x * (x^2 - 1) = -(β * x * (1 + x) * (1 - x)) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx1))]
  exact mul_le_mul hc hdef (sub_nonneg.mpr hx1) (by positivity)

/-- All constants may depend on the fixed pair. The source of the scalar
deficit decays at twice the rate used for the Green comparison. -/
theorem exterior_bounds {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ q R C B D : ℝ, 0 < q ∧ 1 ≤ R ∧ 0 < C ∧ 0 < B ∧ 0 < D ∧
      ∀ u ∈ Ici R,
        |U.2 u| + |deriv U.2 u| ≤ C * Real.exp (-q * u) ∧
        |1 - U.1 u| ≤ B * Real.exp (-q * u) ∧
        |(n : ℝ)^2 / u^2 * U.2 u ^ 2 * U.1 u + β * U.1 u * (U.1 u ^ 2 - 1)| ≤
          D * Real.exp (-q * u) := by
  obtain ⟨μ, C, ρ, hμ, hC, hρ, ha⟩ := magnetic_decay_of_minimum hn hβ hU hmin
  let q := min μ (min 1 (Real.sqrt (β / 4)))
  have hb : 0 < β / 4 := by positivity
  have hq : 0 < q := lt_min hμ (lt_min zero_lt_one (Real.sqrt_pos.mpr hb))
  have hqm : q ≤ μ := min_le_left _ _
  have hq1 : q ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hqb : q ^ 2 ≤ β / 4 := by
    have hh : q ≤ Real.sqrt (β / 4) := (min_le_right _ _).trans (min_le_right _ _)
    exact ((sq_le_sq₀ hq.le (Real.sqrt_nonneg _)).mpr hh).trans_eq (Real.sq_sqrt hb.le)
  obtain ⟨R, hall⟩ := eventually_atTop.mp (((eventually_ge_atTop ρ).and
    (eventually_ge_atTop (1 / q))).and
      (hU.2.2.2.2.2.2.1.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)))
  have hR := hρ.trans (hall R le_rfl).1.1
  have hqR := (div_le_iff₀' hq).mp (hall R le_rfl).1.2
  have hpos (u : ℝ) (hu : u ∈ Ici R) : 0 < u := zero_lt_one.trans_le (hR.trans hu)
  have ha' (u : ℝ) (hu : u ∈ Ici R) :
      |U.2 u| + |deriv U.2 u| ≤ C * Real.exp (-q * u) :=
    (ha u (hall u hu).1.1).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hqm) (hpos u hu).le)) hC.le)
  let F := fun u => (n : ℝ)^2 / u^2 * U.2 u ^ 2 * U.1 u
  let A := (n : ℝ)^2 * C^2
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcap := RadialCap.scalar_le_one_of_minimum hβ hU hmin
  have hsub : Ici R ⊆ Ioi (0 : ℝ) := fun u hu => hpos u hu
  have hf : ContinuousOn F (Ici R) :=
    ((continuousOn_const.div (continuousOn_id.pow 2)
      (fun u hu => pow_ne_zero 2 (hpos u hu).ne')).mul ((hU.2.1.mono hsub).pow 2)).mul
      (hU.1.mono hsub)
  have hbnd (u : ℝ) (hu : u ∈ Ici R) : |F u| ≤ A * Real.exp (-(q+q)*u) :=
    forcing_estimate (hR.trans hu) (hU.2.2.2.1 u (hpos u hu)).1 (hcap u (hpos u hu))
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (ha' u hu))
  obtain ⟨hφ, _, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  obtain ⟨B, hB, hdef⟩ := deficit_bound hq hq1 hR hqR hA hf hbnd hφ hU.2.2.2.2.2.2.1
    (fun u hu => scalar_inequality (hall u hu).2.le (hcap u (hpos u hu)) hβ hqb (heq u (hpos u hu)).1)
  refine ⟨q, R, C, B, A + 2 * β * B, hq, hR, hC, hB, by positivity, ?_⟩
  intro u hu
  have hx := hcap u (hpos u hu)
  exact ⟨ha' u hu, (abs_of_nonneg (sub_nonneg.mpr hx)).trans_le (hdef u hu),
    scalar_rhs (hU.2.2.2.1 u (hpos u hu)).1 hx hβ (hpos u hu).le hq hA (hbnd u hu)
      (hdef u hu)⟩

end GiantVortex.RadialStatic
end
