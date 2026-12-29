module

public import GiantVortex.RadialSharpMagneticGaussian
public import GiantVortex.SublinearGaussianWindows
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The joint q and q-prime estimates used in Lemma 4.3. These ordinary
supporting results do not assert its scalar or translated magnetic jet bounds.
The radius in the compact-parameter result is the canonical magnetic radius. -/

public section
open Set Filter Asymptotics
open scoped Topology
namespace GiantVortex.RadialCore

theorem deriv_magnetic_remainder {a : ℝ → ℝ} {R u : ℝ}
    (ha : DifferentiableAt ℝ a u) :
    deriv (fun r => a r - (1 - r ^ 2 / R ^ 2)) u = deriv a u + 2 * u / R ^ 2 := by
  have hd := ha.hasDerivAt.sub ((hasDerivAt_const u (1 : ℝ)).sub
    (((hasDerivAt_id u).pow 2).div_const (R ^ 2)))
  have hd' : HasDerivAt (fun r => a r - (1 - r ^ 2 / R ^ 2))
      (deriv a u + 2 * u / R ^ 2) u := by
    convert hd using 1
    · ext r
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [Nat.cast_ofNat, Nat.reduceSub, id_eq, pow_one, mul_one,
        zero_sub, sub_neg_eq_add]
  exact hd'.deriv

theorem exists_uniform_sharp_magnetic_bounds_le (b : ℝ) (hb : 0 < b)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ c > 0, ∃ C > 0, ∃ N : ℕ, 5 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, b ≤ β → β ≤ B →
      ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
        ∀ R : ℝ, 0 < R →
        (fun r => U.2 r - (1 - r ^ 2 / R ^ 2)) =O[𝓝[>] 0] (fun r : ℝ => r ^ 4) →
        2 * L ≤ R ∧
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        ∀ η ∈ Icc L (R / 2),
          0 ≤ q (R - η) ∧
          q (R - η) ≤ C * Real.exp (-c * η ^ 2) / (R * (1 + η)) ∧
          |deriv q (R - η)| ≤ C * Real.exp (-c * η ^ 2) / R := by
  obtain ⟨L, hL, c, hc, C, hC, N, hN, hsharp⟩ :=
    exists_uniform_sharp_scaled_magnetic_bounds_le b hb B hB
  refine ⟨L, hL, c, hc, C, hC, N, hN, ?_⟩
  intro n hn β hβb hβB U hU hmin R hR hE
  obtain ⟨hRL, hbounds⟩ := hsharp n hn β hβb hβB U hU hmin R hR hE
  refine ⟨hRL, ?_⟩
  dsimp only
  intro η hη
  have hη0 : 0 < η := hL.trans_le hη.1
  have hu0 : 0 < R - η := by linarith only [hR, hη.2]
  have hOne : 0 < 1 + η := by positivity
  obtain ⟨hq0, hq, hd0, hd⟩ := hbounds η hη
  have ha := (RadialVariation.magnetic_regularity_of_minimum (by omega : 1 ≤ n) hU hmin).1
  have hda := (ha.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hu0)
  refine ⟨hq0, ?_, ?_⟩
  · apply (le_div_iff₀ (mul_pos hR hOne)).mpr
    convert hq using 1
    ring
  · rw [deriv_magnetic_remainder hda, abs_of_nonneg hd0]
    apply (le_div_iff₀ hR).mpr
    simpa only [mul_comm] using hd

theorem sharp_magnetic_bounds_on_sublinear_windows
    (J : Set (Ioi (0 : ℝ))) (hJ : IsCompact J) :
    ∃ L > 0, ∃ c > 0, ∃ C > 0,
      ∀ α : Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioi (0 : ℝ), β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
        let R := radialMagneticRadius (hN.trans hn) β.property hU hmin
        let q : ℝ → ℝ := fun r => U.2 r - (1 - r ^ 2 / R ^ 2)
        L ≤ R ^ (α : ℝ) ∧ ∀ η ∈ Icc L (R ^ (α : ℝ)),
          0 ≤ q (R - η) ∧
          q (R - η) ≤ C * Real.exp (-c * η ^ 2) / (R * (1 + η)) ∧
          |deriv q (R - η)| ≤ C * Real.exp (-c * η ^ 2) / R := by
  obtain ⟨b, hb, hβb⟩ := hJ.exists_forall_le' continuous_subtype_val.continuousOn
    (fun β _ => β.property)
  obtain ⟨B0, hB0⟩ := hJ.bddAbove_image continuous_subtype_val.continuousOn
  let B : ℝ := max 0 B0
  have hB : 0 ≤ B := le_max_left _ _
  have hβB : ∀ β ∈ J, (β : ℝ) ≤ B := by
    intro β hβ
    exact (hB0 ⟨β, hβ, rfl⟩).trans (le_max_right _ _)
  obtain ⟨L, hL, c, hc, C, hC, N0, hN0, hsharp⟩ :=
    exists_uniform_sharp_magnetic_bounds_le b hb B hB
  obtain ⟨cR, hcR, hlower⟩ := RadialTrial.exists_uniform_radius_lower_bound_le B hB
  refine ⟨L, hL, c, hc, C, hC, ?_⟩
  intro α
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_sublinear_window (α : ℝ) L α.property.1 α.property.2)
  let T0 : ℝ := max 2 T
  have hT0 : 0 < T0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨N1, hN1⟩ := exists_nat_ge (T0 ^ 2 / cR)
  refine ⟨max N0 N1, by omega, ?_⟩
  intro β hβ n hn U hU hmin
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := by omega
  let R := radialMagneticRadius hn2 β.property hU hmin
  have hR := (radialMagneticRadius_characterization hn2 β.property hU hmin R).mpr rfl
  have hscale := hlower n hn2 β β.property (hβB β hβ) U hU hmin R hR.1 hR.2
  have hnlarge : T0 ^ 2 / cR ≤ (n : ℝ) :=
    hN1.trans (by exact_mod_cast (le_max_right N0 N1).trans hn)
  have hprod := (div_le_iff₀ hcR).mp hnlarge
  have hTR : T0 ≤ R := (sq_le_sq₀ hT0.le hR.1.le).mp (by
    nlinarith only [hprod, hscale])
  obtain ⟨_hR2, hhalf, hLα, _hlog⟩ := hT R ((le_max_right 2 T).trans hTR)
  have hbounds := (hsharp n hn0 β (hβb β hβ) (hβB β hβ) U hU hmin R hR.1 hR.2).2
  exact ⟨hLα, fun η hη => hbounds η ⟨hη.1, hη.2.trans hhalf⟩⟩

end GiantVortex.RadialCore
end
