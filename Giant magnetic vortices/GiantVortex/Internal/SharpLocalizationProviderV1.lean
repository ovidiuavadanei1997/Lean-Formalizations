module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.ScalarDerivativeLowerDistance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import GiantVortex.Frozen.EnergyReductionV1

public section
open Set Filter
open scoped Topology
namespace GiantVortex.Internal

-- The cleared polynomial is continuous at zero. Its sign gives a strictly
-- positive left endpoint, so the intermediate value argument stays in (0,∞).
private theorem twelve_bracket {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (s : ℝ) :
    let F := fun t : ℝ => -2 * n^2 / t^3 + b / 2 * t + s
    ∃ x z : ℝ, 0 < x ∧ x < z ∧ F x < 0 ∧ 0 < F z := by
  intro F
  let G := fun t : ℝ => (b / 2 * t + s) * t^3 - 2 * n^2
  have he (t : ℝ) (ht : 0 < t) : F t * t^3 = G t := by
    dsimp only [F, G]
    rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 3 ht.ne')]
    ring
  let z := max 1 ((2 * n^2 + |s| + 1) / (b / 2))
  have hz : 1 ≤ z := le_max_left _ _
  have hz0 := zero_lt_one.trans_le hz
  have hs : 2 * n^2 + |s| + 1 ≤ b / 2 * z :=
    (div_le_iff₀' (half_pos hb)).mp (le_max_right _ _)
  have hc : Continuous G :=
    (((continuous_const.mul continuous_id).add continuous_const).mul
      (continuous_id.pow 3)).sub continuous_const
  have h0 : G 0 < 0 := by
    simp only [G, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_sub]
    exact neg_neg_of_pos (by positivity)
  have hlarge : 0 < G z := by
    have hh : 2 * n^2 < b / 2 * z + s := by linarith only [hs, neg_le_abs s]
    exact sub_pos.mpr (hh.trans_le (le_mul_of_one_le_right
      ((by positivity : 0 ≤ 2 * n^2).trans hh.le) (one_le_pow₀ hz)))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t < 0 :=
    (hc.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hmid : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < z :=
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds hz0).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x, ⟨hx, hxz⟩, hleft⟩ := (hmid.and hsmall).exists
  refine ⟨x, z, hx, hxz, ?_, ?_⟩
  · exact (mul_lt_mul_iff_left₀ (pow_pos hx 3)).mp (by rw [he x hx, zero_mul]; exact hleft)
  · exact (mul_lt_mul_iff_left₀ (pow_pos hz0 3)).mp (by rw [he z hz0, zero_mul]; exact hlarge)

private theorem twelve_zero {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (s : ℝ) :
    ∃ r : ℝ, 0 < r ∧ -2 * n^2 / r^3 + b / 2 * r + s = 0 := by
  let F := fun t : ℝ => -2 * n^2 / t^3 + b / 2 * t + s
  obtain ⟨x, z, hx, hxz, hl, hr⟩ := twelve_bracket hn hb s
  have hc : ContinuousOn F (Icc x z) :=
    ((continuousOn_const.div (continuousOn_id.pow 3)
      (fun _ ht => pow_ne_zero 3 (hx.trans_le ht.1).ne')).add
      (continuousOn_const.mul continuousOn_id)).add continuousOn_const
  obtain ⟨r, hrange, he⟩ : (0 : ℝ) ∈ F '' Icc x z :=
    intermediate_value_Icc hxz.le hc ⟨hl.le, hr.le⟩
  exact ⟨r, hx.trans_le hrange.1, he⟩

-- Mean-value estimate on the positive ray, valid for any positive zero.
private theorem twelve_distance {n b s r R : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hR : 0 < R)
    (hz : -2 * n^2 / r^3 + b / 2 * r + s = 0) :
    |R - r| ≤ |-2 * n^2 / R^3 + b / 2 * R + s| / (b / 2) := by
  let F := fun t : ℝ => -2 * n^2 / t^3 + b / 2 * t + s
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (6 * n^2 / t^4 + b / 2) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hh := (((hasDerivAt_const t (-2 * n^2)).div ((hasDerivAt_id t).pow 3)
      (pow_ne_zero 3 ht0.ne')).add ((hasDerivAt_id t).const_mul (b / 2))).add_const s
    simp only [id_eq] at hh
    convert hh using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq]
      norm_num
      field_simp
      ring
  refine distance_le_of_derivative_lower (f := F) (half_pos hb) hR hr
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_ hz
  intro t ht
  rw [(hd t ht).deriv]
  exact le_add_of_nonneg_left (by positivity)

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem sharp_localization_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, 1 ≤ n →
          let F := fun r : ℝ => -2 * (n : ℝ)^2 / r^3 + (β : ℝ) / 2 * r + surfaceEnergy β
          ∃ r : ℝ, 0 < r ∧ F r = 0 ∧ (∀ s : ℝ, 0 < s → F s = 0 → s = r) ∧
          ∀ hn : N ≤ n, ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            |R - r| ≤ C / R :=
by
  intro J hJ ho
  obtain ⟨b, hb, hbJ⟩ := hJ.exists_forall_le'
    (continuous_subtype_val.continuousOn : ContinuousOn
      (fun β : Ioo (0 : ℝ) 4 => (β : ℝ)) J) (fun β _ => β.property.1)
  obtain ⟨C, hC, N, hN, reduce⟩ := energy_reduction J hJ ho
  refine ⟨C / (b / 2), div_pos hC (half_pos hb), N, hN, ?_⟩
  intro β hβ n hn F
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨r, hr, hz⟩ := twelve_zero hn0 β.property.1 (surfaceEnergy β)
  refine ⟨r, hr, hz, ?_, ?_⟩
  · intro s hs hs0
    have hdist : |s - r| ≤ |F s| / ((β : ℝ) / 2) := twelve_distance β.property.1 hr hs hz
    rw [hs0, abs_zero, zero_div] at hdist
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hdist)
  · intro hnN U hU hmin R
    have hR : 0 < R :=
      ((radialMagneticRadius_characterization (hN.trans hnN) β.property.1 hU hmin R).2 rfl).1
    have hv : |R * F R| ≤ C := (reduce β hβ n hnN U hU hmin).2
    rw [abs_mul, abs_of_pos hR] at hv
    have hres : |F R| ≤ C / R := (le_div_iff₀' hR).mpr hv
    calc
      |R - r| ≤ |F R| / ((β : ℝ) / 2) := twelve_distance β.property.1 hr hR hz
      _ ≤ |F R| / (b / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hb)
        (div_le_div_of_nonneg_right (hbJ β hβ) zero_le_two)
      _ ≤ (C / R) / (b / 2) := div_le_div_of_nonneg_right hres (half_pos hb).le
      _ = C / (b / 2) / R := div_right_comm _ _ _

end GiantVortex.Internal
end
