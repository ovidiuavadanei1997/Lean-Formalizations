module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.Frozen.RadialMagneticRadiusCharacterizationV1
import GiantVortex.Frozen.RadialMinimizerExistenceV1
import GiantVortex.Frozen.BoundaryConvergenceV1
import GiantVortex.IntervalH2Representatives
import GiantVortex.EuclideanPairCalculus
import GiantVortex.RadialRadiusThreshold
import GiantVortex.RadialTranslationDerivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.ShapeLevels

private theorem interface_mono (β : Ioo (0 : ℝ) 4) : StrictMono (interfaceOrbit β).1 :=
  strictMono_of_deriv_pos fun y => ((interfaceOrbit_characterization β).2.1 y).2.2.1

private theorem radial_mono {n : ℕ} {β : ℝ} {U : (ℝ → ℝ) × (ℝ → ℝ)}
    (hn : 1 ≤ n) (hβ : 0 < β) (hU : RadialAdmissible n β U)
    (hmin : ∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) :
    StrictMonoOn U.1 (Ioi 0) := by
  have hsign := ((radial_minimizer_exists n hn β hβ).2 U hU hmin).2.2.2.1
  exact strictMonoOn_of_deriv_pos (convex_Ioi _) hU.1
    (fun r hr => (hsign r (interior_subset hr)).2.2.2.2.1)

/-- Every interior scalar level has a unique crossing on the normalized interface. -/
theorem interface_crossing (β : Ioo (0 : ℝ) 4) :
    ∀ θ : ℝ, 0 < θ → θ < 1 → ∃! y : ℝ, (interfaceOrbit β).1 y = θ := by
  intro θ h₀ h₁
  have h := ((interfaceOrbit_characterization β).1 _).mpr rfl
  obtain ⟨y, _, hy⟩ := isPreconnected_univ.intermediate_value_Ioo
    (l₁ := atBot) (l₂ := atTop) (le_principal_iff.mpr univ_mem) (le_principal_iff.mpr univ_mem)
    h.1.continuous.continuousOn h.2.2.2.2.1 h.2.2.2.2.2.2.1 (show θ ∈ Ioo 0 1 from ⟨h₀, h₁⟩)
  exact ⟨y, hy, fun z hz => (interface_mono β).injective (hz.trans hy.symm)⟩

/-- The positive ray contains exactly one crossing for every degree, including one. -/
theorem radial_crossing (β : Ioo (0 : ℝ) 4) :
    ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∀ n : ℕ, 1 ≤ n →
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), RadialAdmissible n β U →
        (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V) →
          ∃! u : ℝ, 0 < u ∧ U.1 u = θ := by
  intro θ h₀ h₁ n hn U hU hmin
  obtain ⟨u, hu, he⟩ := isPreconnected_Ioi.intermediate_value_Ioo
    (l₁ := 𝓝[>] (0 : ℝ)) (l₂ := atTop) (le_principal_iff.mpr self_mem_nhdsWithin)
    (le_principal_iff.mpr (Ioi_mem_atTop _)) hU.1 hU.2.2.2.2.1 hU.2.2.2.2.2.2.1
    (show θ ∈ Ioo 0 1 from ⟨h₀, h₁⟩)
  exact ⟨u, ⟨hu, he⟩, fun v hv =>
    (radial_mono hn β.property.1 hU hmin).injOn hv.1 hu (hv.2.trans he.symm)⟩

/-- Strictly ordered levels have a positive limiting separation. -/
theorem ordered_separation (β : Ioo (0 : ℝ) 4) :
    ∀ y₁ y₂ : ℝ, (interfaceOrbit β).1 y₁ < (interfaceOrbit β).1 y₂ → 0 < y₂ - y₁ :=
  fun _ _ h => sub_pos.mpr ((interface_mono β).lt_iff_lt.mp h)

open IntervalH2Analysis

-- Each classical jet agrees everywhere with its continuous Sobolev representative.
private theorem scalar_trace {M : ℝ} (hM : 0 < M)
    (V : IntervalH2 (EuclideanSpace ℝ (Fin 2)) (-M) M) (i : Fin 2) (u v : ℝ → ℝ)
    (hu : ∀ y ∈ Icc (-M) M, ContDiffAt ℝ 1 u y)
    (hv : ∀ y ∈ Icc (-M) M, ContDiffAt ℝ 1 v y)
    (he : V.val i.castSucc =ᵐ[volume.restrict (Icc (-M) M)]
      (fun y => WithLp.toLp 2 ![u y, v y])) :
    ∀ y ∈ Icc (-M) M, |u y| ≤ traceConstant (-M) M * ‖V.val‖ := by
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun y => WithLp.toLp 2 ![u y, v y]
  have hc : ContinuousOn z (Icc (-M) M) := fun y hy =>
    (EuclideanPair.contDiffAt_pair (hu y hy) (hv y hy)).continuousAt.continuousWithinAt
  let w : C(Icc (-M) M, EuclideanSpace ℝ (Fin 2)) := ⟨fun y => z y, hc.domRestrict⟩
  have hw : w = representative (neg_lt_self hM) i V :=
    (representative_iff _ i V w).mpr (he.mono fun _ h _ => h)
  intro y hy
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (z y) 0).trans ?_
  change ‖w ⟨y, hy⟩‖ ≤ _
  rw [hw]
  exact norm_representative_apply_le (neg_lt_self hM) i V ⟨y, hy⟩

-- Apply Theorem 10.12 with a singleton coupling interval and enlarge the degree
-- threshold once for positivity of the radial argument and smallness of the error.
private theorem scalar_window (β : Ioo (0 : ℝ) 4) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          let Φ := fun y => U.1 (R + y)
          let f := (interfaceOrbit β).1
          M < R ∧ B / R < δ ∧ ∀ y ∈ Icc (-M) M,
            |Φ y - f y| ≤ B / R ∧ |deriv Φ y - deriv f y| ≤ B / R := by
  obtain ⟨C, hC, N, hN, hgraph⟩ :=
    boundary_convergence {β} isCompact_singleton ordConnected_singleton M hM.le
  let T := traceConstant (-M) M
  have hT : 0 ≤ T := traceConstant_nonneg (neg_lt_self hM)
  let B := T * C + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (mul_nonneg hT hC.le) one_pos
  obtain ⟨L, _, hlarge⟩ := RadialCore.exists_uniform_radius_ge β β.property.1
    (max M (B / δ) + 1) (add_nonneg (hM.le.trans (le_max_left _ _)) zero_le_one)
  refine ⟨B, hB, max N L, hN.trans (le_max_left _ _), ?_⟩
  intro n hn U hU hmin R Φ f
  obtain ⟨hn₀, hn₁⟩ := max_le_iff.mp hn
  have hr := (radialMagneticRadius_characterization (hN.trans hn₀) β.property.1 hU hmin R).mpr rfl
  have hR : max M (B / δ) < R := lt_of_lt_of_le (lt_add_one _)
    (hlarge n hn₁ β le_rfl β.property.2.le U hU hmin R hr.1 hr.2)
  obtain ⟨hMR, hBR⟩ := max_lt_iff.mp hR
  refine ⟨hMR, (div_lt_iff₀ hr.1).mpr ((div_lt_iff₀' hδ).mp hBR), ?_⟩
  have hpos : ∀ y ∈ Icc (-M) M, 0 < R + y := fun y hy => by linarith only [hMR, hy.1]
  obtain ⟨hφ, ha, _⟩ :=
    (radial_minimizer_exists n (le_trans (by decide : 1 ≤ 2) (hN.trans hn₀)) β β.property.1).2
      U hU hmin
  let Γ := fun y => (n : ℝ) / (R + y) * U.2 (R + y)
  let g := (interfaceOrbit β).2
  have hΦ : ∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 Φ y := fun y hy =>
    RadialTranslationCalculus.contDiffAt_translate (hφ.of_le (by simp)) (hpos y hy)
  have hΓ : ∀ y ∈ Icc (-M) M, ContDiffAt ℝ 2 Γ y := fun y hy =>
    RadialTranslationCalculus.contDiffAt_weighted_translate (ha.of_le (by simp)) (hpos y hy)
  have hs := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hf : ContDiff ℝ 2 f := hs.1
  have hg : ContDiff ℝ 2 g := hs.2.1
  obtain ⟨V, he₀, he₁, hV, _⟩ := hgraph β rfl n hn₀ U hU hmin
  have hD : T * ‖V.val‖ ≤ B / R := by
    refine (mul_le_mul_of_nonneg_left hV hT).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.1.le
  have h₀ := scalar_trace hM V 0 (fun y => Φ y - f y) (fun y => Γ y - g y)
    (fun y hy => ((hΦ y hy).sub hf.contDiffAt).of_le (by decide))
    (fun y hy => ((hΓ y hy).sub hg.contDiffAt).of_le (by decide)) he₀
  have h₁ := scalar_trace hM V 1 (fun y => deriv Φ y - deriv f y) (fun y => deriv Γ y - deriv g y)
    (fun y hy => ((hΦ y hy).derivWithin (m := 1) (by decide)).sub
      (hf.contDiffAt.derivWithin (m := 1) (by decide)))
    (fun y hy => ((hΓ y hy).derivWithin (m := 1) (by decide)).sub
      (hg.contDiffAt.derivWithin (m := 1) (by decide))) he₁
  exact fun y hy => ⟨(h₀ y hy).trans hD, (h₁ y hy).trans hD⟩

private theorem lower_slope (β : Ioo (0 : ℝ) 4) {a b : ℝ} (hab : a ≤ b) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      m * |x - y| ≤ |(interfaceOrbit β).1 x - (interfaceOrbit β).1 y| := by
  have hf := (((interfaceOrbit_characterization β).1 _).mpr rfl).1
  obtain ⟨z, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (hf.continuous_deriv (by decide)).continuousOn
  refine ⟨deriv (interfaceOrbit β).1 z, ((interfaceOrbit_characterization β).2.1 z).2.2.1, ?_⟩
  have hsec := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
    (hf.differentiable (by decide)).differentiableOn (fun _ hx => hmin (interior_subset hx))
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_sub_comm ((interfaceOrbit β).1 x), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (hsec x hx y hy hxy).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (hsec y hy x hx hyx).trans (le_abs_self _)

/-- A single degree cutoff and constant control all positions and widths in the
closed range of levels, uniformly over radial minimizers. -/
theorem positions_and_widths (β : Ioo (0 : ℝ) 4) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∃ hN : 2 ≤ N,
      ∀ n : ℕ, ∀ hn : N ≤ n,
        ∀ U : (ℝ → ℝ) × (ℝ → ℝ), ∀ hU : RadialAdmissible n β U,
        ∀ hmin : (∀ V, RadialAdmissible n β V → radialEnergy n β U ≤ radialEnergy n β V),
          let R := radialMagneticRadius (hN.trans hn) β.property.1 hU hmin
          (∀ θ ∈ Icc ε (1 - ε), ∀ y u : ℝ, (interfaceOrbit β).1 y = θ →
            0 < u → U.1 u = θ → |u - R - y| ≤ C / R) ∧
          (∀ θ₁ θ₂ : ℝ, ε ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 1 - ε →
            ∀ y₁ y₂ u₁ u₂ : ℝ, (interfaceOrbit β).1 y₁ = θ₁ → (interfaceOrbit β).1 y₂ = θ₂ →
            0 < u₁ → U.1 u₁ = θ₁ → 0 < u₂ → U.1 u₂ = θ₂ →
            |(u₂ - u₁) - (y₂ - y₁)| ≤ C / R) := by
  intro ε hε hε'
  obtain ⟨a, ha, _⟩ := interface_crossing β (ε / 2) (half_pos hε) (by linarith only [hε'])
  obtain ⟨b, hb, _⟩ := interface_crossing β (1 - ε / 2)
    (by linarith only [hε']) (by linarith only [hε])
  have hmono := interface_mono β
  have hab : a ≤ b := hmono.le_iff_le.mp (by rw [ha, hb]; linarith only [hε'])
  obtain ⟨m, hm, hsec⟩ := lower_slope β hab
  let M := max 1 (max (-a) b)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hMa : -M ≤ a := by
    have h : -a ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [h]
  have hbM : b ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsub : Icc a b ⊆ Icc (-M) M := Icc_subset_Icc hMa hbM
  obtain ⟨B, hB, N, hN, hwindow⟩ := scalar_window β hM (half_pos hε)
  have hD := div_pos hB hm
  refine ⟨B / m + B / m, add_pos hD hD, N, hN, ?_⟩
  intro n hn U hU hmin R
  obtain ⟨hMR, hsmall, hgraph⟩ := hwindow n hn U hU hmin
  have hR : 0 < R := hM.trans hMR
  have hpoint : ∀ x ∈ Icc a b, |U.1 (R + x) - (interfaceOrbit β).1 x| ≤ B / R :=
    fun x hx => (hgraph x (hsub hx)).1
  have hlo : U.1 (R + a) < ε := by
    have h := (abs_lt.mp ((hpoint a ⟨le_rfl, hab⟩).trans_lt hsmall)).2
    linarith only [ha, h]
  have hhi : 1 - ε < U.1 (R + b) := by
    have h := (abs_lt.mp ((hpoint b ⟨hab, le_rfl⟩).trans_lt hsmall)).1
    linarith only [hb, h]
  have hr := radial_mono (le_trans (by decide : 1 ≤ 2) (hN.trans hn)) β.property.1 hU hmin
  have hpa : 0 < R + a := by linarith only [hMa, hMR]
  have hpb : 0 < R + b := by linarith only [hpa, hab]
  have hlevel : ∀ θ ∈ Icc ε (1 - ε), ∀ y u : ℝ, (interfaceOrbit β).1 y = θ →
      0 < u → U.1 u = θ → |u - R - y| ≤ B / m / R := by
    intro θ hθ y u hy hu he
    have hyI : y ∈ Icc a b := by
      refine ⟨hmono.le_iff_le.mp ?_, hmono.le_iff_le.mp ?_⟩
      · rw [ha, hy]
        exact (half_le_self hε.le).trans hθ.1
      · rw [hb, hy]
        exact hθ.2.trans (sub_le_sub_left (half_le_self hε.le) _)
    have hleft : R + a < u := (hr.lt_iff_lt hpa hu).mp (by rw [he]; exact hlo.trans_le hθ.1)
    have hright : u < R + b := (hr.lt_iff_lt hu hpb).mp (by rw [he]; exact hθ.2.trans_lt hhi)
    have hxI : u - R ∈ Icc a b := ⟨by linarith only [hleft], by linarith only [hright]⟩
    rw [div_right_comm B m R]
    refine (le_div_iff₀' hm).mpr ((hsec _ hxI _ hyI).trans ?_)
    have h := hpoint _ hxI
    rw [show R + (u - R) = u by ring, he] at h
    rw [hy, abs_sub_comm]
    exact h
  constructor
  · intro θ hθ y u hy hu he
    exact (hlevel θ hθ y u hy hu he).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD.le) hR.le)
  · intro θ₁ θ₂ h₁ hlt h₂ y₁ y₂ u₁ u₂ hy₁ hy₂ hu₁ he₁ hu₂ he₂
    have p₁ := hlevel θ₁ ⟨h₁, hlt.le.trans h₂⟩ y₁ u₁ hy₁ hu₁ he₁
    have p₂ := hlevel θ₂ ⟨h₁.trans hlt.le, h₂⟩ y₂ u₂ hy₂ hu₂ he₂
    rw [show (u₂ - u₁) - (y₂ - y₁) = (u₂ - R - y₂) - (u₁ - R - y₁) by ring, add_div]
    exact (abs_sub _ _).trans (add_le_add p₂ p₁)

end GiantVortex.ShapeLevels
end
