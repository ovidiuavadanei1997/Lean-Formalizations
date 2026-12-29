module

public import GiantVortex.RadialDirectLimit
import Mathlib.Tactic.Positivity

/-! The direct method in the radial coordinate. The kinetic energies control
the weak derivative limits. Fatou controls the other two terms on the same
subsequence, without assuming that mass stays in a fixed annulus. -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.RadialDirect

theorem attainment {n : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : 0 < β) :
    ∃ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U ∧
      ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V := by
  obtain ⟨m, B, U, hlo, hU, hf, hb, hmin⟩ := minimizing_sequence n hβ
  have ho (i : ℕ) (r : ℝ) (hr : 0 < r) : ((U i).2 r - 1)^2 ≤ 2 * r^2 * B :=
    (magnetic_origin_bound hn hβ (hU i) hr).trans (mul_le_mul_of_nonneg_left (hb i) (by positivity))
  obtain ⟨σ, b, d, M, D, C, P, hσ, hf1, ha1, hM, hD, hC, hP, hsum⟩ :=
    select_energies hβ hU hf (fun i => by simpa using ho i 1 zero_lt_one) hb hmin
  obtain ⟨φ, τ, hτ, hφ', hcφ, hsφ, hiD, hbD⟩ :=
    weighted_compactness (w := fun r => r) (f := fun i => (U (σ i)).1)
      continuousOn_id (fun _ hr => hr)
      (fun i A B hA hAB => ((hU (σ i)).2.2.1 A B hA hAB).1)
      (fun i => (hU (σ i)).2.2.2.2.2.2.2.2.2.1) hf1 hD
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨a, ρ, hρ, ha, hca, hsa, hiM, hbM⟩ :=
    weighted_compactness (w := fun r => (n : ℝ)^2 / (2 * r)) (f := fun i => (U (σ (τ i))).2)
      ((continuousOn_const (c := (n : ℝ)^2)).div
        ((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id)
        (fun (r : ℝ) hr => (mul_pos (zero_lt_two : (0 : ℝ) < 2) (show 0 < r from hr)).ne'))
      (fun r hr => by have : 0 < r := hr; positivity)
      (fun i A B hA hAB => ((hU (σ (τ i))).2.2.1 A B hA hAB).2.1)
      (fun i => (hU (σ (τ i))).2.2.2.2.2.2.2.2.1)
      (ha1.comp hτ.tendsto_atTop) (hM.comp hτ.tendsto_atTop)
  let κ := σ ∘ τ ∘ ρ
  let V := U ∘ κ
  have hκ : Tendsto κ atTop atTop :=
    hσ.tendsto_atTop.comp (hτ.tendsto_atTop.comp hρ.tendsto_atTop)
  have hV : ∀ i, RadialAdmissible n β (V i) := fun i => hU (κ i)
  have hφ (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      Tendsto (fun i => (V i).1 r) atTop (𝓝 (φ r)) := (hφ' r hr).comp hρ.tendsto_atTop
  have hnφ (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : 0 ≤ φ r :=
    ge_of_tendsto' (hφ r hr) (fun i => ((hV i).2.2.2.1 r hr).1)
  have hna (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : 0 ≤ a r :=
    ge_of_tendsto' (ha r hr) (fun i => ((hV i).2.2.2.1 r hr).2)
  have he : Tendsto (fun i => radialEnergy n β (V i) - m) atTop (𝓝 0) := by
    have hl : Tendsto (fun i => radialEnergy n β (V i)) atTop (𝓝 m) := hmin.comp hκ
    simpa only [sub_self] using hl.sub_const m
  obtain ⟨ha0, ham⟩ := magnetic_limit (v := fun i => (V i).2) ha he
    (fun i => ho (κ i)) (fun i _ _ hs hst => magnetic_near_minimum hn (hV i) hlo hs hst)
  have hsub := hτ.tendsto_atTop.comp hρ.tendsto_atTop
  obtain ⟨hiC, hbC⟩ := density_fatou
    (F := fun i r => (n : ℝ)^2 / r * (V i).2 r^2 * (V i).1 r^2)
    (f := fun r => (n : ℝ)^2 / r * a r^2 * φ r^2)
    (fun i => (hV i).2.2.2.2.2.2.2.2.2.2.1)
    (fun i r hr => by have : 0 < r := hr; positivity)
    (fun r hr => (((ha r hr).pow 2).const_mul _).mul ((hφ r hr).pow 2))
    (((continuousOn_const.div continuousOn_id (fun _ hr => ne_of_gt hr)).mul
      (hca.pow 2)).mul (hcφ.pow 2)) (hC.comp hsub)
  obtain ⟨hiP, hbP⟩ := density_fatou
    (F := fun i r => β / 2 * r * (1 - (V i).1 r^2)^2)
    (f := fun r => β / 2 * r * (1 - φ r^2)^2)
    (fun i => (hV i).2.2.2.2.2.2.2.2.2.2.2)
    (fun i r hr => by have : 0 < r := hr; positivity)
    (fun r hr => ((((hφ r hr).pow 2).const_sub 1).pow 2).const_mul _)
    ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_const.sub (hcφ.pow 2)).pow 2)) (hP.comp hsub)
  obtain ⟨h0, hfInf, haInf⟩ := energy_traces hn hβ
    (fun A B hA hAB => (hsφ A B hA hAB).1) hnφ hna ha0 ham hiD hiC hiP
  have hv : RadialAdmissible n β (φ, a) := by
    refine ⟨hcφ, hca, ?_, fun r hr => ⟨hnφ r hr, hna r hr⟩,
      h0, ha0, hfInf, haInf, hiM, hiD, hiC, hiP⟩
    intro x y hx hxy
    obtain ⟨h1, h2, h3⟩ := hsφ x y hx hxy
    obtain ⟨h4, h5, h6⟩ := hsa x y hx hxy
    exact ⟨h1, h4, h2, h3, h5, h6⟩
  have hle : radialEnergy n β (φ, a) ≤ m :=
    (energy_parts hβ hv).2.2.2.2.trans_le
      ((add_le_add (add_le_add (add_le_add hbM hbD) hbC) hbP).trans_eq hsum)
  exact ⟨(φ, a), hv, fun W hW => hle.trans (hlo W hW)⟩

end GiantVortex.RadialDirect
end
