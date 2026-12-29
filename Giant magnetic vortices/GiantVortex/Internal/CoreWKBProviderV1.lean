module

public import GiantVortex.Frozen.RecessiveSelectionV1
public import GiantVortex.RadialCoreWKBSymbolData
public import GiantVortex.RadialIntrinsicFrame
public import GiantVortex.RadialUniformRadiusEventually
public import GiantVortex.CoreWKBFiniteWindow
public import GiantVortex.CoreWKBFrameNumeric
public import GiantVortex.ClosedIntervalJetRestriction
public import GiantVortex.CoreWKBReflection
public import GiantVortex.WeberQuotientWindow
public import GiantVortex.MovingScaleGaussianSeparation
public import GiantVortex.MovingCubicRadiusError
public import GiantVortex.RecessiveCoefficientLower
public import GiantVortex.FiniteWeberUniformBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set MeasureTheory Filter
open scoped Topology
namespace GiantVortex.Internal

theorem core_weber_asymptotics_v1 :
    ∀ J : Set (Ioo (0 : ℝ) 4), IsCompact J → OrdConnected J →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, L₀ ≤ L →
      ∀ α αhat : Ioo (0 : ℝ) (1 / 3), (α : ℝ) < (αhat : ℝ) →
        ∃ N : ℕ, ∃ hN : 2 ≤ N,
          ∀ U : J → Ici N → (ℝ → ℝ) × (ℝ → ℝ),
          ∀ hU : (∀ (β : J) (n : Ici N), RadialAdmissible (n : ℕ) (β.1 : ℝ) (U β n)),
          ∀ hmin : (∀ (β : J) (n : Ici N) V, RadialAdmissible (n : ℕ) (β.1 : ℝ) V →
            radialEnergy (n : ℕ) (β.1 : ℝ) (U β n) ≤ radialEnergy (n : ℕ) (β.1 : ℝ) V),
          let R : J → Ici N → ℝ := fun β n =>
            radialMagneticRadius (hN.trans n.property) β.1.property.1 (hU β n) (hmin β n)
          let M : J → Ici N → ℝ := fun β n => R β n ^ (α : ℝ)
          let T : J → Ici N → ℝ := fun β n => R β n ^ (αhat : ℝ)
          let I : J → Ici N → Set ℝ := fun β n => Icc L (T β n)
          let Φ : J → Ici N → ℝ → ℝ := fun β n η => (U β n).1 (R β n - η)
          let Γ : J → Ici N → ℝ → ℝ := fun β n η =>
            (n : ℕ) / (R β n - η) * (U β n).2 (R β n - η)
          let Ψ : J → Ici N → ℝ → ℝ := fun β n η => Real.sqrt (R β n - η) * Φ β n η
          let p : J → Ici N → ℝ → ℝ := fun β n η =>
            Real.sqrt (Γ β n η ^ 2 - (β.1 : ℝ) - 1 / (4 * (R β n - η) ^ 2))
          let S : J → Ici N → ℝ → ℝ := fun β n η => ∫ s in L..η, p β n s
          let D : J → Ici N → ℝ → ℝ := fun β n η =>
            (Real.sqrt (p β n η))⁻¹ * Real.exp (-S β n η)
          let G : J → Ici N → ℝ → ℝ := fun β n η =>
            (1 / 2 : ℝ) * (Real.sqrt (p β n η))⁻¹ * Real.exp (S β n η)
          ∀ d g : J → Ici N → ℝ → ℝ,
          (∀ (β : J) (n : Ici N), ContDiffOn ℝ 2 (d β n) (I β n) ∧ ContDiffOn ℝ 2 (g β n) (I β n)) →
          (∀ (β : J) (n : Ici N) η, η ∈ I β n →
            derivWithin (derivWithin (d β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * d β n η ∧
            derivWithin (derivWithin (g β n) (I β n)) (I β n) η =
                (p β n η ^ 2 + (β.1 : ℝ) * Φ β n η ^ 2) * g β n η) →
          (∀ (β : J) (n : Ici N),
            d β n (T β n) = D β n (T β n) ∧
            derivWithin (d β n) (I β n) (T β n) = derivWithin (D β n) (I β n) (T β n) ∧
            derivWithin (g β n) (I β n) L * G β n L =
                g β n L * derivWithin (G β n) (I β n) L ∧
            d β n L * derivWithin (g β n) (I β n) L -
                derivWithin (d β n) (I β n) L * g β n L = 1) →
          let A : J → Ici N → ℝ := fun β n =>
            Ψ β n L * derivWithin (g β n) (I β n) L -
              derivWithin (Ψ β n) (I β n) L * g β n L
          let b : J → Ici N → ℝ := fun β n => 2 * (n : ℕ) / R β n ^ 2
          let coefficient : J → Ici N → ℝ := fun β n =>
            (Real.sqrt (R β n))⁻¹ * A β n * (Real.sqrt (b β n))⁻¹ *
              Real.exp (b β n * L ^ 2 / 2) * L ^ (-(β.1 : ℝ) / (2 * b β n))
          ∀ A_lim : J → ℝ,
          (∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ (β : J) (n : Ici N), N₁ ≤ (n : ℕ) →
            |(Real.sqrt (R β n))⁻¹ * A β n - A_lim β| < ε) →
          (∃ a : ℝ, 0 < a ∧ ∀ β, a ≤ |A_lim β|) →
          ∃ r : J → Ici N → ℝ → ℝ, ∃ N₂ : ℕ,
            (∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
              L < M β n ∧ M β n < T β n ∧ T β n < R β n ∧
              ContDiffOn ℝ 1 (r β n) (Icc (-M β n) (-L)) ∧
              ∀ y ∈ Icc (-M β n) (-L),
                (U β n).1 (R β n + y) =
                  coefficient β n * |y| ^ (((β.1 : ℝ) / b β n - 1) / 2) *
                    Real.exp (-b β n * y ^ 2 / 2) * (1 + r β n y)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N₃ : ℕ, ∀ (β : J) (n : Ici N),
              max N₂ N₃ ≤ (n : ℕ) → ∀ y ∈ Icc (-M β n) (-L),
                |r β n y| + |derivWithin (r β n) (Icc (-M β n) (-L)) y| / p β n (-y) ≤
                  C / L ^ 2 + ε) :=
by
  intro J hJ hJord
  obtain ⟨Lr, hLr, c, hc, Cr, hCr, hselect⟩ := recessive_selection J hJ hJord
  obtain ⟨Ls, hLs, Ks, hKs, hsymbol⟩ := RadialFiniteWeber.exists_core_weber_symbol_data J hJ hJord
  obtain ⟨Lf, hLf, Cf, hCf, hframe⟩ := RadialFiniteWeber.exists_intrinsic_frame_bounds J hJ hJord
  let K := Ks + Cf + 1
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hKs, hCf]
  have hKsK : Ks ≤ K := by dsimp only [K]; linarith only [hCf]
  have hCfK : Cf ≤ K := by dsimp only [K]; linarith only [hKs]
  have hK0 := zero_le_one.trans hK
  let Lbase := max Lr (max Ls Lf)
  obtain ⟨L₀, hL₀, hbase, hsmall⟩ := FiniteWeber.exists_common_smallness_cutoff Lbase (2 * K ^ 2) (by positivity)
  let C := 81 * (3 + 10 * K + 8 * K ^ 2 + (3 / 2 : ℝ) * (K + K ^ 3))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨L₀, hL₀, C, hC, ?_⟩
  intro L hL α αhat hα
  have hLrL : Lr ≤ L := (le_max_left _ _).trans (hbase.trans hL)
  have hLsL : Ls ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (hbase.trans hL)
  have hLfL : Lf ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans (hbase.trans hL)
  have hL1 : 1 ≤ L := hLs.trans hLsL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hsmallK : 2 * K ^ 2 / L ^ 2 ≤ 1 := (hsmall L hL).2.trans (by norm_num)
  have hsmallf : Cf / L ^ 2 ≤ 1 / 4 := by
    apply le_trans _ (hsmall L hL).2
    apply div_le_div_of_nonneg_right _ (sq_nonneg L)
    nlinarith only [hCfK, hK, mul_nonneg (sub_nonneg.mpr hK) hK0]
  let α₁ : Ioo (0 : ℝ) 1 := ⟨α, α.property.1, by linarith only [α.property.2]⟩
  let αhat₁ : Ioo (0 : ℝ) 1 := ⟨αhat, αhat.property.1, by linarith only [αhat.property.2]⟩
  obtain ⟨CL, hCL, hselect⟩ := hselect L hLrL
  obtain ⟨N, hN, hselect⟩ := hselect α₁ αhat₁ hα
  refine ⟨N, hN, ?_⟩
  intro U hU hmin R M T I Φ Γ Ψ p S D G d g hreg hODE hnorm A b coefficient Alim hconv hsep
  let B : J → Ici N → ℝ := fun β n =>
    d β n L * derivWithin (Ψ β n) (I β n) L - derivWithin (d β n) (I β n) L * Ψ β n L
  have hsel := hselect U hU hmin d g hreg hODE hnorm
  obtain ⟨Nrel, hrelative⟩ := hsel.2 Alim hconv hsep
  obtain ⟨Ns, hNs, hsym⟩ := hsymbol αhat₁ L hLsL
  obtain ⟨Nf, hNf, hfr⟩ := hframe αhat₁ L hLfL
  have hlarge : ∀ᶠ r : ℝ in atTop,
      (r ^ (α : ℝ)) ^ 3 / r ≤ 1 / L ^ 2 ∧
      (9 * CL) * Real.exp (-c * (r ^ (αhat : ℝ)) ^ 2 + Cr * (r ^ (α : ℝ)) ^ 2) ≤ 1 / L ^ 2 := by
    filter_upwards [CoreWKB.eventually_moving_cube_small (H := 1) α.property.2
      (one_div_pos.mpr (sq_pos_of_pos hL0)),
      CoreWKB.eventually_two_scale_gaussian_small (C := Cr) (H := 9 * CL) hα αhat.property.1 hc
        (by positivity) (one_div_pos.mpr (sq_pos_of_pos hL0))] with r hr hg
    exact ⟨by simpa only [one_mul] using hr.le, hg.le⟩
  obtain ⟨Nr, _hNr, hrad⟩ := RadialFiniteWeber.canonical_radius_eventually J hJ hlarge
  obtain ⟨a, ha, hsep⟩ := hsep
  obtain ⟨Na, hclose⟩ := hconv (a / 2) (half_pos ha)
  let N₂ := max Ns (max Nf (max Nrel (max Nr Na)))
  let H : J → Ici N → ℝ → ℝ := fun β n x => coefficient β n *
    x ^ (((β.1 : ℝ) / b β n - 1) / 2) * Real.exp (-b β n * x ^ 2 / 2)
  let inward : J → Ici N → ℝ → ℝ := fun β n x => Φ β n x / H β n x - 1
  let r : J → Ici N → ℝ → ℝ := fun β n y => inward β n (-y)
  have hactual : ∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
      ContDiffOn ℝ 1 (inward β n) (Icc L (M β n)) ∧
      (∀ x ∈ Icc L (M β n), Φ β n x = H β n x * (1 + inward β n x)) ∧
      ∀ x ∈ Icc L (M β n),
        |inward β n x| + |derivWithin (inward β n) (Icc L (M β n)) x| / p β n x ≤ C / L ^ 2 := by
    intro β n hn
    have hns : Ns ≤ n.1 := (le_max_left _ _).trans hn
    have hnf : Nf ≤ n.1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hnr₁ : max Nrel (max Nr Na) ≤ n.1 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hnrel : Nrel ≤ n.1 := (le_max_left _ _).trans hnr₁
    have hnr₂ : max Nr Na ≤ n.1 := (le_max_right _ _).trans hnr₁
    have hnr : Nr ≤ n.1 := (le_max_left _ _).trans hnr₂
    have hna : Na ≤ n.1 := (le_max_right _ _).trans hnr₂
    obtain ⟨hLM, hMT, hTR, hposrep, _⟩ := hsel.1 β n
    have hR0 : 0 < R β n := hL0.trans (hLM.trans (hMT.trans hTR))
    have hsmallR := hrad β.1 β.2 n.1 hnr (U β n) (hU β n) (hmin β n)
    obtain ⟨_, _, hb, _, _, hpc, hdata⟩ := hsym β.1 β.2 n.1 hns (U β n) (hU β n) (hmin β n)
    obtain ⟨_, _, _, ed, eg, hed, _heg, hfdata⟩ :=
      hfr β.1 β.2 n.1 hnf (U β n) (hU β n) (hmin β n)
        (d β n) (g β n) (hreg β n).1 (hreg β n).2 (hODE β n) (hnorm β n)
    have hA : A β n ≠ 0 := by
      have hlower := RecessiveSelection.scaled_coefficient_lower (Real.sqrt_pos.mpr hR0)
        (hsep β) (hclose β n hna)
      exact abs_pos.mp ((mul_pos (half_pos ha) (Real.sqrt_pos.mpr hR0)).trans_le hlower)
    have hsub : Icc L (M β n) ⊆ I β n := fun x hx => ⟨hx.1, hx.2.trans hMT.le⟩
    have hframejets : ∀ x ∈ I β n,
        |derivWithin (d β n) (I β n) x| ≤ 4 * p β n x * d β n x ∧
        |derivWithin (g β n) (I β n) x| ≤ 4 * p β n x * g β n x ∧
        |ed x| + |derivWithin ed (I β n) x| / p β n x ≤ Cf / L ^ 2 := by
      intro x hx
      obtain ⟨_, _, _, hdval, hgval, herr⟩ := hfdata x hx
      have hp0 : 0 < p β n x := (hposrep x hx).1
      have hD : 0 < D β n x :=
        mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp0)) (Real.exp_pos _)
      have hG : 0 < G β n x :=
        mul_pos (mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr hp0))) (Real.exp_pos _)
      exact CoreWKB.frame_slopes_and_error hp0 hD hG hdval hgval hsmallf herr
    have hq := CoreWKB.quotient_window_bound (A := A β n) (B := B β n) hLM hMT.le
      (hreg β n).1 (hreg β n).2
      (fun x hx => ⟨(hposrep x hx).1, (hposrep x hx).2.1, (hposrep x hx).2.2.1.le⟩)
      (fun x hx => ⟨(hframejets x hx).1, (hframejets x hx).2.1⟩)
    have hqjet : ∀ x ∈ Icc L (M β n),
        |(B β n / A β n) * (g β n x / d β n x)| +
          |derivWithin (fun t => (B β n / A β n) * (g β n t / d β n t)) (Icc L (M β n)) x| /
            p β n x ≤ 1 / L ^ 2 := by
      intro x hx
      calc
        _ ≤ 9 * sSup ((fun y => |B β n| * g β n y / (|A β n| * d β n y)) '' Icc L (M β n)) := hq.2 x hx
        _ ≤ 9 * (CL * Real.exp (-c * T β n ^ 2 + Cr * M β n ^ 2)) :=
          mul_le_mul_of_nonneg_left (hrelative β n hnrel) (by norm_num)
        _ = (9 * CL) * Real.exp (-c * T β n ^ 2 + Cr * M β n ^ 2) := by ring
        _ ≤ _ := hsmallR.2
    have hpK : ∀ x ∈ Icc L (M β n), 0 < p β n x ∧ x ≤ K * p β n x := by
      intro x hx
      have hd := hdata x (hsub hx)
      exact ⟨(hposrep x (hsub hx)).1, hd.2.2.1.trans
        (mul_le_mul_of_nonneg_right hKsK (zero_le_one.trans hd.2.1))⟩
    have hsharp : ∀ x ∈ Icc L (M β n),
        |p β n x - (b β n * x - (β.1 : ℝ) / (2 * b β n * x))| ≤ K * (1 / x ^ 3 + x ^ 2 / R β n) := by
      intro x hx
      have hx0 := hL0.trans_le hx.1
      exact (hdata x (hsub hx)).2.2.2.1.trans (mul_le_mul_of_nonneg_right hKsK (by positivity))
    have hrough : ∀ x ∈ Icc L (M β n),
        |p β n x - b β n * x| ≤ K * (1 / x + x ^ 2 / R β n) := by
      intro x hx
      have hx0 := hL0.trans_le hx.1
      exact (hdata x (hsub hx)).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hKsK (by positivity))
    have hpjet : ∀ x ∈ Icc L (M β n), |derivWithin (p β n) (Icc L (M β n)) x| ≤ K := by
      intro x hx
      rw [CoreWKB.derivWithin_restrict_Icc hLM hMT.le (hpc.of_le (by norm_num)) hx]
      exact (hdata x (hsub hx)).2.2.2.2.2.trans hKsK
    have hedjet : ∀ x ∈ Icc L (M β n),
        |ed x| + |derivWithin ed (Icc L (M β n)) x| / p β n x ≤ K / L ^ 2 := by
      intro x hx
      rw [CoreWKB.derivWithin_restrict_Icc hLM hMT.le hed hx]
      exact (hframejets x (hsub hx)).2.2.trans (div_le_div_of_nonneg_right hCfK (sq_nonneg L))
    have hMR : 2 * M β n ≤ R β n := (hdata (M β n) ⟨hLM.le, hMT.le⟩).1
    exact CoreWKB.finite_window_remainder hL1 hLM hMR hK hb hA hsmallR.1 hsmallK
      ((hpc.of_le (by norm_num)).mono hsub) hpK hrough hpjet hsharp
      (fun x hx => (hposrep x (hsub hx)).2.1.ne')
      (fun x hx => (hposrep x (hsub hx)).2.2.2)
      (fun x hx => (hfdata x (hsub hx)).2.2.2.1)
      (hed.mono hsub) hedjet hq.1 hqjet
  have href : ∀ (β : J) (n : Ici N), N₂ ≤ (n : ℕ) →
      ContDiffOn ℝ 1 (r β n) (Icc (-M β n) (-L)) ∧
      ∀ y ∈ Icc (-M β n) (-L),
        |r β n y| + |derivWithin (r β n) (Icc (-M β n) (-L)) y| / p β n (-y) ≤ C / L ^ 2 := by
    intro β n hn
    exact CoreWKB.reflected_correction (hsel.1 β n).1 (hactual β n hn).1 (hactual β n hn).2.2
  refine ⟨r, N₂, ?_, ?_⟩
  · intro β n hn
    have hgeom := hsel.1 β n
    refine ⟨hgeom.1, hgeom.2.1, hgeom.2.2.1, (href β n hn).1, ?_⟩
    intro y hy
    have hx : -y ∈ Icc L (M β n) := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
    have hy0 : y ≤ 0 := by linarith only [hy.2, hL0]
    simpa only [Φ, H, r, sub_neg_eq_add, neg_sq, abs_of_nonpos hy0] using
      (hactual β n hn).2.1 (-y) hx
  · intro ε hε
    refine ⟨0, ?_⟩
    intro β n hn y hy
    exact ((href β n ((le_max_left _ _).trans hn)).2 y hy).trans (le_add_of_nonneg_right hε.le)

end GiantVortex.Internal
end
