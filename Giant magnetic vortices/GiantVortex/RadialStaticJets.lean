module

public import GiantVortex.RadialStaticTailEstimates
import GiantVortex.RadialScalarMonotonicityOfMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Derivative estimates from the terminal flux and the radial equations,
extended over the compact interval remaining to the left of the tail. -/

public section
open Set Filter
namespace GiantVortex.RadialStatic

private theorem drift_estimate {u d : ℝ} (hu : 1 ≤ u) : |u⁻¹ * d| ≤ |d| := by
  have hp := zero_lt_one.trans_le hu
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hu)

private theorem jet_estimate {u x p z a b w F B C D E t : ℝ}
    (hu : 1 ≤ u) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hm : |a| + |b| ≤ C * t)
    (hs : |1 - x| ≤ B * t) (hd : |p| ≤ E * t) (hF : |F| ≤ D * t)
    (he : z + u⁻¹ * p = F) (ha : w - u⁻¹ * b = 2 * a * x^2) :
    |a| + |1 - x| + (|b| + |p|) + (|w| + |z|) ≤
      (3*C + B + 2*E + D) * t := by
  have hz : |z| ≤ |F| + |p| := by
    rw [eq_sub_of_add_eq he]
    exact (abs_sub _ _).trans (add_le_add le_rfl (drift_estimate hu))
  have hw : |w| ≤ 2 * |a| + |b| := by
    rw [eq_add_of_sub_eq ha]
    refine (abs_add_le _ _).trans (add_le_add ?_ (drift_estimate hu))
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx hx1)
  linarith only [hm, hs, hd, hF, hz, hw, abs_nonneg b]

private theorem extend_tail {q R A : ℝ} {S : ℝ → ℝ} (hA : 0 < A)
    (hc : ContinuousOn S (Icc 1 R))
    (ht : ∀ u ∈ Ici R, S u ≤ A * Real.exp (-q * u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Ici (1 : ℝ), S u ≤ C * Real.exp (-q * u) := by
  have hh : ContinuousOn (fun u => S u * Real.exp (q * u)) (Icc 1 R) :=
    hc.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro u hu
  rcases le_total R u with hr | hr
  · exact (ht u hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hh' := hb u ⟨hu, hr⟩
    rw [Real.norm_eq_abs] at hh'
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr ((le_abs_self _).trans
      (hh'.trans (le_max_right _ _)))

private theorem jets_continuous {f : ℝ → ℝ} {R : ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContinuousOn f (Icc 1 R) ∧ ContinuousOn (deriv f) (Icc 1 R) ∧
      ContinuousOn (deriv (deriv f)) (Icc 1 R) := by
  have hsub : Icc (1 : ℝ) R ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans_le hx.1
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ⟨hf.continuousOn.mono hsub, hd.continuousOn.mono hsub,
    (hd.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub⟩

/-- The order zero, one and two terms of the exponential estimate, with
a single pair of positive constants on the whole interval from one. -/
theorem tail_of_minimum {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u ∈ Ici (1 : ℝ),
      |U.2 u| + |1 - U.1 u| + (|deriv U.2 u| + |deriv U.1 u|) +
        (|deriv (deriv U.2) u| + |deriv (deriv U.1) u|) ≤ C * Real.exp (-c * u) := by
  obtain ⟨q, R, C, B, D, hq, hR, hC, hB, hD, hbound⟩ := exterior_bounds hn hβ hU hmin
  obtain ⟨hφ, ha, heq⟩ := RadialVariation.classical_equations_of_minimum hn hU hmin
  let G := fun u => (n : ℝ)^2 / u^2 * U.2 u ^ 2 * U.1 u + β * U.1 u * (U.1 u ^ 2 - 1)
  have hp (u : ℝ) (hu : u ∈ Ici R) : 0 < u := zero_lt_one.trans_le (hR.trans hu)
  have hsub : Ici R ⊆ Ioi (0 : ℝ) := fun u hu => hp u hu
  have hc : ContinuousOn G (Ici R) :=
    (((continuousOn_const.div (continuousOn_id.pow 2)
      (fun u hu => pow_ne_zero 2 (hp u hu).ne')).mul ((hU.2.1.mono hsub).pow 2)).mul
      (hU.1.mono hsub)).add ((continuousOn_const.mul (hU.1.mono hsub)).mul
        (((hU.1.mono hsub).pow 2).sub continuousOn_const))
  have hflux : ∀ u ∈ Ici R, HasDerivAt (fun s => s * deriv U.1 s) (u * G u) u := by
    intro u hu
    convert (RadialVariation.scalar_regularity_of_minimum hU hmin).2 u (hp u hu) using 1
    dsimp only [G]
    field_simp [(hp u hu).ne']
  have hd := scalar_flux_bound hq hR hD.le (hφ.differentiableOn (by norm_num))
      (RadialScalarTurn.scalar_deriv_nonneg_of_minimum hn hβ hU hmin) hU.2.2.2.2.2.2.1 hc hflux
      (fun u hu => (hbound u hu).2.2)
  let E := D * (1 / q + 1 / q^2)
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨hcφ, hcφ', hcφ''⟩ := jets_continuous (R := R) hφ
  obtain ⟨hca, hca', hca''⟩ := jets_continuous (R := R) ha
  have htot := ((hca.abs.add ((continuousOn_const (c := (1 : ℝ))).sub hcφ).abs).add
    (hca'.abs.add hcφ'.abs)).add (hca''.abs.add hcφ''.abs)
  obtain ⟨K, hK, hh⟩ := extend_tail (q := q) (show 0 < 3*C+B+2*E+D by positivity) htot
    (fun u hu => jet_estimate (hR.trans hu) (hU.2.2.2.1 u (hp u hu)).1
      (RadialCap.scalar_le_one_of_minimum hβ hU hmin u (hp u hu)) (hbound u hu).1
      (hbound u hu).2.1 (hd u hu).2 (hbound u hu).2.2 (heq u (hp u hu)).1 (heq u (hp u hu)).2)
  exact ⟨q, K, hq, hK, hh⟩

end GiantVortex.RadialStatic
end
