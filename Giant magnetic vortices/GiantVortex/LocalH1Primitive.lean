module

public import GiantVortex.RadialH1Primitive
public import GiantVortex.WeakDerivativeConstancy
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Ordinary unelaborated source-faithful primitive producers. Neither the
unknown Sobolev function nor its primitive is assumed locally AC.
-/

public section
open scoped ContDiff

open Set Function MeasureTheory Filter
open scoped Topology

namespace GiantVortex.RadialH1Ordinary

theorem positive_interval_containing_test {ψ : ℝ → ℝ}
    (hcompact : HasCompactSupport ψ) (hsupport : tsupport ψ ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ a ≤ b ∧ tsupport ψ ⊆ Ioo a b := by
  let K : Set ℝ := insert 1 (tsupport ψ)
  have hKcompact : IsCompact K := hcompact.isCompact.insert 1
  have hKnonempty : K.Nonempty := ⟨1, mem_insert_iff.mpr (Or.inl rfl)⟩
  have hKpositive : K ⊆ Ioi (0 : ℝ) := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact zero_lt_one
    · exact hsupport hx
  obtain ⟨u, hu⟩ := hKcompact.exists_isLeast hKnonempty
  obtain ⟨v, hv⟩ := hKcompact.exists_isGreatest hKnonempty
  have hu0 : 0 < u := hKpositive hu.1
  have hu1 : u ≤ 1 := hu.2 (mem_insert 1 _)
  have hv1 : 1 ≤ v := hv.2 (mem_insert 1 _)
  have huv : u ≤ v := hu.2 hv.1
  refine ⟨u / 2, v + 1, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro x hx
  have hxK : x ∈ K := mem_insert_of_mem 1 hx
  have hux : u ≤ x := hu.2 hxK
  have hxv : x ≤ v := hv.2 hxK
  exact ⟨by linarith, by linarith⟩

theorem locallyIntegrableOn_of_local_l2_positive {u : ℝ → ℝ}
    (hu : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp u 2 (volume.restrict (Icc a b))) :
    LocallyIntegrableOn u (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  have ha : 0 < x / 2 := by linarith
  have hab : x / 2 ≤ 2 * x := by linarith
  refine ⟨Icc (x / 2) (2 * x), ?_, (hu _ _ ha hab).integrable (by norm_num)⟩
  exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))

theorem contDiff_absolutelyContinuous_interval {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (a b : ℝ) : AbsolutelyContinuousOnInterval ψ a b := by
  obtain ⟨hψdiff, hψderiv⟩ := contDiff_infty_iff_deriv.1 hψ
  have hi : IntervalIntegrable (deriv ψ) volume a b :=
    hψderiv.continuous.intervalIntegrable a b
  have hprimitive := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a)
    (by exact left_mem_uIcc)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => ψ a) a b :=
    (LipschitzWith.const (ψ a)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hconst.fun_add hprimitive).congr
  intro x _
  have hFTC := intervalIntegral.integral_deriv_eq_sub
    (a := a) (b := x) (fun t _ => hψdiff t) (hψderiv.continuous.intervalIntegrable a x)
  linarith only [hFTC]

theorem local_l2_primitive_regularity {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp g 2 (volume.restrict (Icc a b))) (C : ℝ) :
    (∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (fun x : ℝ => C + ∫ t in 1..x, g t) a b) ∧
      ContinuousOn (fun x : ℝ => C + ∫ t in 1..x, g t) (Ioi 0) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ x : ℝ, x ∈ Icc a b →
        HasDerivAt (fun y : ℝ => C + ∫ t in 1..y, g t) (g x) x := by
  have hlocal (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (fun x : ℝ => C + ∫ t in 1..x, g t) a b ∧
        ∀ᵐ x : ℝ, x ∈ Icc a b →
          HasDerivAt (fun y : ℝ => C + ∫ t in 1..y, g t) (g x) x := by
    have hA : 0 < min a 1 := lt_min ha zero_lt_one
    have hAB : min a 1 ≤ max b 1 := (min_le_right a 1).trans (le_max_right b 1)
    have hbase : (1 : ℝ) ∈ Icc (min a 1) (max b 1) :=
      ⟨min_le_right a 1, le_max_right b 1⟩
    have hreg := l2_primitive_ac_and_ae_derivative (C := C) hAB hbase (hg _ _ hA hAB)
    have hsubset : Icc a b ⊆ Icc (min a 1) (max b 1) :=
      fun x hx => ⟨(min_le_left a 1).trans hx.1, hx.2.trans (le_max_left b 1)⟩
    refine ⟨hreg.1.mono ?_, ?_⟩
    · simpa only [uIcc_of_le hab, uIcc_of_le hAB] using hsubset
    · filter_upwards [hreg.2] with x hx hxI
      exact hx (hsubset hxI)
  refine ⟨fun a b ha hab => (hlocal a b ha hab).1, ?_,
    fun a b ha hab => (hlocal a b ha hab).2⟩
  intro x hx
  have hx0 : 0 < x := hx
  have ha : 0 < x / 2 := by linarith
  have hab : x / 2 ≤ 2 * x := by linarith
  have hAC := (hlocal (x / 2) (2 * x) ha hab).1
  have hN : uIcc (x / 2) (2 * x) ∈ 𝓝 x := by
    rw [uIcc_of_le hab]
    exact Icc_mem_nhds (by linarith) (by linarith)
  exact (hAC.continuousOn.continuousAt hN).continuousWithinAt

theorem local_l2_primitive_weak_identity {g ψ : ℝ → ℝ}
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp g 2 (volume.restrict (Icc a b)))
    (hψ : ContDiff ℝ ∞ ψ) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ Ioi 0) :
    (∫ x : ℝ, (∫ t in 1..x, g t) * deriv ψ x) = -(∫ x : ℝ, g x * ψ x) := by
  obtain ⟨a, b, ha, ha1, h1b, hab, hs⟩ :=
    positive_interval_containing_test hψcompact hψsupport
  have hψa : ψ a = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact (lt_irrefl a) (hs hx).1
  have hψb : ψ b = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact (lt_irrefl b) (hs hx).2
  have hlocal := l2_primitive_test_identity (g := g) (ψ := ψ) (C := 0)
    hab ⟨ha1, h1b⟩ (hg a b ha hab)
    (contDiff_absolutelyContinuous_interval hψ a b) hψa hψb
  have hlocal' : (∫ x in a..b, (∫ t in 1..x, g t) * deriv ψ x) =
      -(∫ x in a..b, g x * ψ x) := by simpa only [zero_add] using hlocal
  have hsleft : support (fun x : ℝ => (∫ t in 1..x, g t) * deriv ψ x) ⊆ Ioc a b := by
    intro x hx
    have hdnonzero : deriv ψ x ≠ 0 := fun hzero => hx (by simp only [hzero, mul_zero])
    have hxψ : x ∈ tsupport ψ := support_deriv_subset hdnonzero
    exact ⟨(hs hxψ).1, (hs hxψ).2.le⟩
  have hsright : support (fun x : ℝ => g x * ψ x) ⊆ Ioc a b := by
    intro x hx
    have hψnonzero : ψ x ≠ 0 := fun hzero => hx (by simp only [hzero, mul_zero])
    have hxψ : x ∈ tsupport ψ := subset_tsupport ψ hψnonzero
    exact ⟨(hs hxψ).1, (hs hxψ).2.le⟩
  rwa [intervalIntegral.integral_eq_integral_of_support_subset hsleft,
    intervalIntegral.integral_eq_integral_of_support_subset hsright] at hlocal'

end GiantVortex.RadialH1Ordinary

end
