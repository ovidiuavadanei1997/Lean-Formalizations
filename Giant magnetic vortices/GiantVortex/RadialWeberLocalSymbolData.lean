module

public import GiantVortex.RadialWeberMomentumConvergence
public import GiantVortex.InterfaceWKBSymbol
public import GiantVortex.RadialFiniteWeberProfiles
public import GiantVortex.RadialFiniteWeberSymbolCalculus
import GiantVortex.RadialRadiusSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Positivity and closed-window regularity of the actual finite momentum
eventually follow from its proved limit and the actual minimizer regularity. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialFiniteWeber

theorem eventually_canonical_local_symbol_data
    (J : Set (Ioo (0 : ℝ) 4)) (hJ : IsCompact J)
    (βs : ℕ → Ioo (0 : ℝ) 4) (hβJ : ∀ j, βs j ∈ J)
    (β : Ioo (0 : ℝ) 4) (hβ : Tendsto (fun j => (βs j : ℝ)) atTop (𝓝 (β : ℝ)))
    (n : ℕ → ℕ) (hn : ∀ j, 2 ≤ n j) (hninf : Tendsto n atTop atTop)
    (U : ℕ → (ℝ → ℝ) × (ℝ → ℝ))
    (hU : ∀ j, RadialAdmissible (n j) (βs j) (U j))
    (hmin : ∀ j V, RadialAdmissible (n j) (βs j) V →
      radialEnergy (n j) (βs j) (U j) ≤ radialEnergy (n j) (βs j) V) :
    let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
    let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
    let p : ℕ → ℝ → ℝ := fun j η =>
      Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
    ∀ L : ℝ, 2 ≤ L → ∀ M : ℝ, ∀ᶠ j in atTop,
      M < R j ∧ ContDiffOn ℝ 2 (Γ j) (Icc L M) ∧ ContDiffOn ℝ 2 (p j) (Icc L M) ∧
        ∀ η ∈ Icc L M, 0 < p j η := by
  let R : ℕ → ℝ := fun j => radialMagneticRadius (hn j) (βs j).property.1 (hU j) (hmin j)
  let Γ : ℕ → ℝ → ℝ := fun j η => (n j : ℝ) / (R j - η) * (U j).2 (R j - η)
  let p : ℕ → ℝ → ℝ := fun j η =>
    Real.sqrt (Γ j η ^ 2 - (βs j : ℝ) - 1 / (4 * (R j - η) ^ 2))
  dsimp only
  intro L hL M
  let m : ℝ := Real.sqrt (β : ℝ) / 2 * L
  have hm : 0 < m := mul_pos (half_pos (Real.sqrt_pos.mpr β.property.1))
    (lt_of_lt_of_le zero_lt_two hL)
  have hp := tendstoUniformlyOn_canonical_momentum J hJ βs hβJ β hβ n hn hninf U hU hmin
    L (zero_le_two.trans hL) M
  have hRinf : Tendsto R atTop atTop :=
    RadialCore.tendsto_magneticRadius_of_degrees n hn hninf
      (fun j => (βs j : ℝ)) (fun j => (βs j).property.1) 4 (by norm_num)
      (fun j => (βs j).property.2.le) U hU hmin
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hp) (m / 2) (half_pos hm),
    hRinf.eventually (eventually_gt_atTop M)] with j hj hRj
  have hpj (η : ℝ) (hη : η ∈ Icc L M) : 0 < p j η := by
    have hd : |Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ)) - p j η| < m / 2 := hj η hη
    have hb := ((InterfaceWKB.limiting_momentum_properties β hL).2 η hη.1).2.2.2
    have hlow : m ≤ Real.sqrt ((interfaceOrbit β).2 (-η) ^ 2 - (β : ℝ)) :=
      (mul_le_mul_of_nonneg_left hη.1 (half_pos (Real.sqrt_pos.mpr β.property.1)).le).trans hb
    linarith only [(abs_lt.mp hd).2, hlow, hm]
  have hΓ : ContDiffOn ℝ 2 (Γ j) (Icc L M) := (reflected_profiles_contDiffOn_closed_of_minimum
    ((Nat.le_succ 1).trans (hn j)) (hU j) (hmin j) hRj).2
  refine ⟨hRj, hΓ, ?_, hpj⟩
  exact positive_symbol_contDiffOn hΓ (fun η hη => (sub_pos.mpr (hη.2.trans_lt hRj)).ne')
    (fun η hη => Real.sqrt_pos.mp (hpj η hη))

end GiantVortex.RadialFiniteWeber
end
