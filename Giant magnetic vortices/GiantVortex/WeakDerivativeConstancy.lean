module

public import GiantVortex.CompactTestPrimitive
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

public section
open scoped ContDiff

open Set Function MeasureTheory Filter
open scoped Topology Distributions

namespace GiantVortex.RadialH1Ordinary

theorem integrable_mul_of_positive_test {h ψ : ℝ → ℝ}
    (hh : LocallyIntegrableOn h (Ioi 0)) (hψ : ContDiff ℝ ∞ ψ)
    (hψcompact : HasCompactSupport ψ) (hψsupport : tsupport ψ ⊆ Ioi 0) :
    Integrable (fun x : ℝ => ψ x * h x) := by
  let φ : TestFunction ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ ℝ ⊤ :=
    ⟨ψ, hψ, hψcompact, hψsupport⟩
  simpa only [smul_eq_mul, φ, TestFunction.coe_mk] using φ.integrable_smul hh

/-- A locally integrable function whose weak derivative vanishes on the
positive ray is a constant almost everywhere on that entire ray. The constant
is fixed using one produced mass-one test, before any other test is chosen. -/
theorem ae_constant_of_zero_weak_derivative_positive {h : ℝ → ℝ}
    (hh : LocallyIntegrableOn h (Ioi 0))
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi 0 → (∫ x : ℝ, h x * deriv ψ x) = 0) :
    ∃ C : ℝ, h =ᵐ[volume.restrict (Ioi 0)] (fun _ : ℝ => C) := by
  obtain ⟨η, hη, hηcompact, hηsupport, hηint, hηmass⟩ :=
    exists_normalized_test_in_interval (a := (1 : ℝ)) (b := 2) (by linarith)
  have hηpositive : tsupport η ⊆ Ioi (0 : ℝ) :=
    fun x hx => zero_lt_one.trans (hηsupport hx).1
  have hηh : Integrable (fun x : ℝ => η x * h x) :=
    integrable_mul_of_positive_test hh hη hηcompact hηpositive
  let C : ℝ := ∫ x : ℝ, η x * h x
  have hsub : LocallyIntegrableOn (fun x : ℝ => h x - C) (Ioi 0) := by
    simpa only [Pi.sub_def] using hh.sub (locallyIntegrableOn_const C)
  have hzero : ∀ᵐ x : ℝ, x ∈ Ioi (0 : ℝ) → h x - C = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub
    intro ψ hψ hψcompact hψsupport
    have hψint : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψcompact
    have hψh : Integrable (fun x : ℝ => ψ x * h x) :=
      integrable_mul_of_positive_test hh hψ hψcompact hψsupport
    let Ω : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
    let ηtest : TestFunction Ω ℝ ⊤ := ⟨η, hη, hηcompact, hηpositive⟩
    let ψtest : TestFunction Ω ℝ ⊤ := ⟨ψ, hψ, hψcompact, hψsupport⟩
    let ζ : TestFunction Ω ℝ ⊤ := ψtest - (∫ x : ℝ, ψ x) • ηtest
    have hζformula (x : ℝ) : ζ x = ψ x - (∫ t : ℝ, ψ t) * η x := by
      simp only [ζ, sub_apply, smul_apply, smul_eq_mul, ψtest, ηtest, TestFunction.coe_mk]
    have hζmass : (∫ x : ℝ, ζ x) = 0 := by
      simp_rw [hζformula]
      rw [integral_sub hψint (hηint.const_mul (∫ x : ℝ, ψ x)),
        integral_const_mul, hηmass, mul_one, sub_self]
    let K : Set ℝ := insert 1 (tsupport ψ ∪ tsupport η)
    have hKcompact : IsCompact K :=
      (hψcompact.isCompact.union hηcompact.isCompact).insert 1
    have hKnonempty : K.Nonempty := ⟨1, mem_insert_iff.mpr (Or.inl rfl)⟩
    have hKpositive : K ⊆ Ioi (0 : ℝ) := by
      intro x hx
      change x ∈ insert 1 (tsupport ψ ∪ tsupport η) at hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact zero_lt_one
      · rcases hx with hx | hx
        · exact hψsupport hx
        · exact hηpositive hx
    obtain ⟨u, hu⟩ := hKcompact.exists_isLeast hKnonempty
    obtain ⟨v, hv⟩ := hKcompact.exists_isGreatest hKnonempty
    have huv : u ≤ v := hu.2 hv.1
    have hu0 : 0 < u := hKpositive hu.1
    have hIpositive : Icc u v ⊆ Ioi (0 : ℝ) :=
      fun x hx => hu0.trans_le hx.1
    have hζK : support (ζ : ℝ → ℝ) ⊆ K := by
      intro x hx
      apply mem_insert_of_mem
      by_contra hxnot
      have hxψ : x ∉ tsupport ψ := fun h => hxnot (Or.inl h)
      have hxη : x ∉ tsupport η := fun h => hxnot (Or.inr h)
      have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxψ
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxη
      exact hx (by rw [hζformula, hψ0, hη0, mul_zero, sub_self])
    have hζsupport : support (ζ : ℝ → ℝ) ⊆ Icc u v :=
      fun x hx => ⟨hu.2 (hζK hx), hv.2 (hζK hx)⟩
    have hprimitive := compact_primitive_of_integral_zero huv ζ.contDiff hζsupport hζmass
    let Φ : ℝ → ℝ := fun x => ∫ t in u..x, ζ t
    have hΦderiv : deriv Φ = (ζ : ℝ → ℝ) :=
      funext fun x => (hprimitive.2.2.2.2 x).deriv
    have hΦpositive : tsupport Φ ⊆ Ioi (0 : ℝ) :=
      hprimitive.2.2.2.1.trans hIpositive
    have hζzero : (∫ x : ℝ, ζ x * h x) = 0 := by
      simpa only [hΦderiv, mul_comm] using
        hweak Φ hprimitive.2.1 hprimitive.2.2.1 hΦpositive
    have hζproduct : (∫ x : ℝ, ζ x * h x) =
        (∫ x : ℝ, ψ x * h x) - (∫ x : ℝ, ψ x) * C := by
      simp_rw [hζformula, sub_mul, mul_assoc]
      rw [integral_sub hψh (hηh.const_mul (∫ x : ℝ, ψ x)), integral_const_mul]
    have hduality : (∫ x : ℝ, ψ x * h x) = (∫ x : ℝ, ψ x) * C :=
      sub_eq_zero.mp (hζproduct ▸ hζzero)
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hψh (hψint.mul_const C), integral_mul_const, hduality, sub_self]
  refine ⟨C, (ae_restrict_iff' measurableSet_Ioi).2 ?_⟩
  filter_upwards [hzero] with x hx hxpositive
  exact sub_eq_zero.mp (hx hxpositive)

end GiantVortex.RadialH1Ordinary

end
