module

public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
public import GiantVortex.Frozen.SurfaceEnergyCharacterizationV1
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.Compact
import GiantVortex.LogarithmicWindowExponent
import GiantVortex.LogarithmicWindowGeometry
import GiantVortex.RadialUniformRadiusEventually
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import GiantVortex.Frozen.ExactReducedDensitiesV1
import GiantVortex.Frozen.BulkExpansionV1
import GiantVortex.Frozen.BoundaryExteriorEnergyV1
import GiantVortex.Frozen.CutoffCancellationV1

public section
open MeasureTheory Set Filter
namespace GiantVortex.Internal

-- Both Gaussian errors are absorbed at the same logarithmic cutoff.
private theorem twelve_absorb {c a M R Z : ℝ} (hR : 0 < R) (hZ : 0 < Z)
    (hl : Real.log R ≤ c * M^2) (ha : c ≤ a) :
    Z + Z * R * Real.exp (-a * M^2) ≤ 2 * Z := by
  have hh := hl.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have hg : R * Real.exp (-a * M^2) ≤ 1 := by
    calc
      _ = Real.exp (Real.log R + -a * M^2) := by rw [Real.exp_add, Real.exp_log hR]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hh])
  rw [mul_assoc, two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right hZ.le hg)

private theorem twelve_split {M R : ℝ} (hMR : M < R) {w : ℝ → ℝ}
    (hi : IntegrableOn w (Ioi (-R))) :
    (∫ y in Ioi (-R), w y) =
      (∫ y in Ioc (-R) (-M), w y) + (∫ y in Ioi (-M), w y) := by
  have h := neg_le_neg hMR.le
  rw [← Ioc_union_Ioi_eq_Ioi h]
  exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi h))

private theorem twelve_energy {n R b M s T L U H Y e B E Z : ℝ}
    (hT : T = n^2 / R^2 + (L + U))
    (hL : |L - b / 4 * (R - M)^2| ≤ 2 * B)
    (hU : U = R * H + Y + e) (he : |e| ≤ E)
    (hk : |(n^2 / R^2 + b / 4 * (R - M)^2 + R * H + Y) -
           (n^2 / R^2 + b / 4 * R^2 + s * R)| ≤ 2 * Z) :
    |T - (n^2 / R^2 + b / 4 * R^2 + s * R)| ≤ 4 * B + 2 * E + 2 * Z := by
  rw [abs_le] at hL he hk ⊢
  constructor <;> linarith only [hT, hL.1, hL.2, hU, he.1, he.2, hk.1, hk.2]

-- The reduced virial identity from Lemma 9.2 is in the undoubled normalization.
private theorem twelve_variation {n R b M s L U D Y e B E Z : ℝ} (hR : 0 < R)
    (hv : 0 = -n^2 / R^2 + (L + U))
    (hL : |L - b / 4 * (R - M)^2| ≤ 2 * B)
    (hU : U = R * D + Y + e) (he : |e| ≤ E)
    (hk : |(-2 * n^2 / R^2 + b / 2 * (R - M)^2 + 2 * R * D + 2 * Y) -
           (-2 * n^2 / R^2 + b / 2 * R^2 + s * R)| ≤ 2 * Z) :
    |R * (-2 * n^2 / R^3 + b / 2 * R + s)| ≤ 4 * B + 2 * E + 2 * Z := by
  have hscale : R * (-2 * n^2 / R^3 + b / 2 * R + s) =
      -2 * n^2 / R^2 + b / 2 * R^2 + s * R := by field_simp
  have hdouble : 0 = -2 * n^2 / R^2 + 2 * (L + U) := by
    calc
      0 = 2 * (-n^2 / R^2 + (L + U)) := by rw [← hv, mul_zero]
      _ = _ := by ring
  rw [hscale]
  rw [abs_le] at hL he hk ⊢
  constructor <;> linarith only [hdouble, hL.1, hL.2, hU, he.1, he.2, hk.1, hk.2]

end GiantVortex.Internal
end

public section
open MeasureTheory Set Filter
open scoped Topology
namespace GiantVortex.Internal

theorem energy_reduction_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
        ∀ β : Ioo (0 : ℝ) 4, β ∈ J → ∀ n : ℕ, ∀ hn : N ≤ n,
          ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
          ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
            let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
            |radialEnergy n β U - ((n : ℝ)^2 / R^2 + (β : ℝ) / 4 * R^2 + surfaceEnergy β * R)| ≤ C ∧
            |R * (-2 * (n : ℝ)^2 / R^3 + (β : ℝ) / 2 * R + surfaceEnergy β)| ≤ C :=
by
  intro J hJ ho
  obtain ⟨cb, hcb, core⟩ := bulk_expansion J hJ ho
  obtain ⟨ck, Z, hck, hZ, cancel⟩ := cutoff_cancellation J hJ.closure
  let c := min cb ck / 2
  have hc : 0 < c := half_pos (lt_min hcb hck)
  have hcmin : c < min cb ck := half_lt_self (lt_min hcb hck)
  let A := 1 + 1 / c
  have hA : 0 < A := add_pos zero_lt_one (one_div_pos.mpr hc)
  obtain ⟨B, hB, Nb, hNb, bulk⟩ := core A
  obtain ⟨E, hE, Ne, _, outer⟩ := boundary_exterior_energy J hJ ho A hA
  obtain ⟨Ng, _, geom⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ
    (logarithmic_window_eventually A 1 hA)
  refine ⟨4 * B + 2 * E + 2 * Z, by positivity, max Nb (max Ne Ng),
    hNb.trans (le_max_left _ _), ?_⟩
  intro β hβ n hn U hU hmin R
  obtain ⟨hnb, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hne, hng⟩ := max_le_iff.mp hn'
  have hn1 : 1 ≤ n := by omega
  let M := A * Real.sqrt (Real.log R)
  obtain ⟨h2, hm, _⟩ := geom β hβ n hng U hU hmin
  have hR : 1 ≤ R := le_trans one_le_two h2.le
  have hr := zero_lt_one.trans_le hR
  have hM : 1 ≤ M := hm.le
  have hl : Real.log R ≤ c * M^2 := logarithmic_window_exponent_lower hc le_rfl hR
  have eb := twelve_absorb hr hB hl (hcmin.le.trans (min_le_left _ _))
  have ek := twelve_absorb hr hZ hl (hcmin.le.trans (min_le_right _ _))
  obtain ⟨hMR, bh, bj⟩ := bulk β hβ n hnb U hU hmin M hM le_rfl
  obtain ⟨_, errors, oh, oj⟩ := outer β hβ n hne U hU hmin M hM le_rfl
  have eh := (le_add_of_nonneg_right (abs_nonneg _)).trans errors
  have ej := (le_add_of_nonneg_left (abs_nonneg _)).trans errors
  obtain ⟨ch, cj⟩ := cancel β hβ n hn1 R hr M hM
  obtain ⟨S, _, _, _, hS, ih, ij, energy, virial⟩ :=
    (exact_reduced_densities β).1 n hn1 U hU hmin
  have he : S = R := hS (hNb.trans hnb)
  rw [he] at ih ij energy virial
  rw [twelve_split hMR ih] at energy
  rw [twelve_split hMR ij] at virial
  exact ⟨twelve_energy energy (bh.trans eb) oh eh (ch.trans ek),
    twelve_variation hr virial (bj.trans eb) oj ej (cj.trans ek)⟩

end GiantVortex.Internal
end
