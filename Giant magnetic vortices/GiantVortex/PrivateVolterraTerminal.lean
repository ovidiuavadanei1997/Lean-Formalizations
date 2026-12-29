module

public import GiantVortex.PrivateScalarRayLimits

/-! Finite quotient limits eliminate the actual integration constant. -/

public section

open Set Filter
open scoped Topology

namespace GiantVortex.PrivateVolterraTerminal

private theorem positive_terminal_not_tendsto {c b A : ℝ}
    (v vp D J : ℝ → ℝ) (hb : 0 < b)
    (hd : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hDpos : ∀ x ∈ Iic c, 0 < D x)
    (hDzero : Tendsto D atBot (𝓝 0))
    (hJzero : Tendsto J atBot (𝓝 0))
    (hflux : ∀ x ∈ Iic c, (D x) ^ 2 * vp x = b + J x) :
    ¬ Tendsto v atBot (𝓝 A) := by
  have hsmall : ∀ᶠ x : ℝ in atBot, D x < 1 ∧ -(b / 2) < J x :=
    (hDzero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).and
      (hJzero.eventually (eventually_gt_nhds (by linarith : -(b / 2) < (0 : ℝ))))
  obtain ⟨T, hT⟩ := eventually_atBot.mp hsmall
  let d := min c T
  have hsub : Iic d ⊆ Iic c := fun _ hx => hx.trans (min_le_left c T)
  have hd' : ∀ x ∈ Iic d, HasDerivWithinAt v (vp x) (Iic d) x :=
    fun x hx => (hd x (hsub hx)).mono hsub
  have hlo : ∀ x ∈ Iic d, b / 2 ≤ vp x := by
    intro x hx
    have hpx := hDpos x (hsub hx)
    have htx := hT x (hx.trans (min_le_right c T))
    have hs : 0 < (D x) ^ 2 := sq_pos_of_pos hpx
    have hsone : (D x) ^ 2 ≤ 1 := by nlinarith [htx.1]
    have hprod : b / 2 ≤ (D x) ^ 2 * vp x := by
      rw [hflux x (hsub hx)]
      linarith only [htx.2]
    have hdiv : b / 2 / (D x) ^ 2 ≤ vp x :=
      (div_le_iff₀ hs).2 (by simpa only [mul_comm] using hprod)
    have hbase : b / 2 ≤ b / 2 / (D x) ^ 2 := by
      apply (le_div_iff₀ hs).2
      exact mul_le_of_le_one_right (by positivity) hsone
    exact hbase.trans hdiv
  exact PrivateScalarRayLimits.not_tendsto_of_pos_lower_slope v vp
    (by positivity : 0 < b / 2) hd' hlo

theorem terminal_constant_eq_zero {c b A : ℝ}
    (v vp D J : ℝ → ℝ)
    (hd : ∀ x ∈ Iic c, HasDerivWithinAt v (vp x) (Iic c) x)
    (hDpos : ∀ x ∈ Iic c, 0 < D x)
    (hDzero : Tendsto D atBot (𝓝 0))
    (hJzero : Tendsto J atBot (𝓝 0))
    (hv : Tendsto v atBot (𝓝 A))
    (hflux : ∀ x ∈ Iic c, (D x) ^ 2 * vp x = b + J x) : b = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hb | hb
  · have hdneg : ∀ x ∈ Iic c,
        HasDerivWithinAt (fun t => -v t) (-vp x) (Iic c) x :=
      fun x hx => (hd x hx).fun_neg
    have hfluxneg : ∀ x ∈ Iic c,
        (D x) ^ 2 * (-vp x) = -b + (-J x) := by
      intro x hx
      nlinarith only [hflux x hx]
    exact (positive_terminal_not_tendsto (fun t => -v t) (fun t => -vp t)
      D (fun t => -J t) (neg_pos.mpr hb) hdneg hDpos hDzero
      (by simpa only [neg_zero] using hJzero.neg) hfluxneg) hv.neg
  · exact (positive_terminal_not_tendsto v vp D J hb hd hDpos hDzero hJzero hflux) hv

end GiantVortex.PrivateVolterraTerminal

end
