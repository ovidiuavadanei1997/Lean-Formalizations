module

public import GiantVortex.ProfileStateLocalCalculus
public import GiantVortex.EventualLocalAscoli
import Mathlib.Tactic.Linarith

/-! Local compactness for pairs of profiles on expanding positive-radius
domains. The continuous auxiliary curves agree with the literal profiles on
every fixed interval eventually; one subsequence works on all intervals. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.ProfileCompactness

theorem exists_subseq_of_expanding_c2_bounds
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hRinf : Tendsto R atTop atTop)
    (f g : ℕ → ℝ → ℝ)
    (hf : ∀ j, ContDiffOn ℝ 2 (f j) (Ioi (-R j)))
    (hg : ∀ j, ContDiffOn ℝ 2 (g j) (Ioi (-R j)))
    (hlocal : ∀ T : ℝ, 0 ≤ T → ∃ C > 0, ∀ᶠ j in atTop,
      ∀ y ∈ Icc (-T) T,
        |f j y| ≤ C ∧ |g j y| ≤ C ∧ |deriv (f j) y| ≤ C ∧ |deriv (g j) y| ≤ C ∧
          |deriv (deriv (f j)) y| ≤ C ∧ |deriv (deriv (g j)) y| ≤ C) :
    ∃ W : C(ℝ, Fin 4 → ℝ), ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∀ T : ℝ, TendstoUniformlyOn
        (fun j y => (![f (κ j) y, deriv (f (κ j)) y,
          g (κ j) y, deriv (g (κ j)) y] : Fin 4 → ℝ))
        (W : ℝ → Fin 4 → ℝ) atTop (Icc (-T) T) := by
  let Wn : ℕ → C(ℝ, Fin 4 → ℝ) := fun j =>
    ⟨fun y => ![f j (max y (-R j / 2)), deriv (f j) (max y (-R j / 2)),
        g j (max y (-R j / 2)), deriv (g j) (max y (-R j / 2))],
      ProfileStateCalculus.continuous_pair_state_clamp (hf j) (hg j)
        (by linarith only [hR j])⟩
  have hbounds : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ j : ℕ, N ≤ j → (∀ x ∈ Icc (-T) T, ‖Wn j x‖ ≤ C) ∧
        ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T,
          ‖Wn j y - Wn j x‖ ≤ C * ‖y - x‖ := by
    intro T hT
    obtain ⟨C,hC,hjets⟩ := hlocal T hT
    have hev : ∀ᶠ j in atTop,
        (∀ x ∈ Icc (-T) T, ‖Wn j x‖ ≤ C) ∧
        ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T,
          ‖Wn j y - Wn j x‖ ≤ C * ‖y - x‖ := by
      filter_upwards [hjets, hRinf.eventually (eventually_ge_atTop (2 * T + 1))] with j hj hRT
      have hpos : ∀ y ∈ Icc (-T) T, -R j < y := by
        intro y hy
        linarith only [hRT, hy.1, hT]
      have hmax : ∀ y ∈ Icc (-T) T, max y (-R j / 2) = y := by
        intro y hy
        exact max_eq_left (by linarith only [hRT, hy.1])
      have hpair := ProfileStateCalculus.pair_state_window_bounds hC.le
        (fun y hy => (hf j).contDiffAt (Ioi_mem_nhds (hpos y hy)))
        (fun y hy => (hg j).contDiffAt (Ioi_mem_nhds (hpos y hy))) hj
      constructor
      · intro y hy
        simpa only [Wn, ContinuousMap.coe_mk, hmax y hy] using hpair.1 y hy
      · intro x hx y hy
        simpa only [Wn, ContinuousMap.coe_mk, hmax x hx, hmax y hy] using hpair.2 x hx y hy
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    exact ⟨C,hC.le,N,hN⟩
  obtain ⟨W,κ,hκ,hconv⟩ :=
    RealCurveCompactness.exists_strictMono_tendstoUniformlyOn_Icc_of_eventual_local_bounds Wn hbounds
  refine ⟨W,κ,hκ,fun T => (hconv T).congr ?_⟩
  filter_upwards [(hRinf.comp hκ.tendsto_atTop).eventually
    (eventually_ge_atTop (2 * |T| + 1))] with j hj
  intro y hy
  change 2 * |T| + 1 ≤ R (κ j) at hj
  have hmax : max y (-R (κ j) / 2) = y :=
    max_eq_left (by linarith only [hj,hy.1,le_abs_self T])
  simp only [Wn, ContinuousMap.coe_mk, hmax]

end GiantVortex.ProfileCompactness
end
