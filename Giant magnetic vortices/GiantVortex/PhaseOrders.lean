module

public import GiantVortex.PhaseTransfer
public import GiantVortex.PhaseContinuity
public import GiantVortex.InterfaceAllOrderLeft
public import GiantVortex.InterfaceAllOrderRight
public import GiantVortex.GaussianPolynomialAbsorption
import GiantVortex.InterfaceSmoothness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Differentiate the two transferred estimates. Retain the polynomial
absorption and differentiation arguments of InterfaceUniformDerivativeBounds,
using the two rates proved from the midpoint argument. -/
public section

open Set

namespace GiantVortex.Midpoint

theorem transferred_orders (m : Ioo (0 : ℝ) 4 → ℝ)
    (hm : ∀ β, (interfaceOrbit β).1 (m β) = 1 / 2)
    (K : Set (Ioo (0 : ℝ) 4)) (hK : IsCompact K)
    {b : ℝ} (hb : 0 < b) (hlo : ∀ β ∈ K, b ≤ (β : ℝ)) :
    ContinuousOn m K ∧
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i : K,
      (∀ y : ℝ, y ≤ -1 →
        |iteratedDeriv k (interfaceOrbit i.val).1 y| +
          |iteratedDeriv k (fun t => (interfaceOrbit i.val).2 t + Real.sqrt (i.val : ℝ) * t) y| ≤
        C * Real.exp (-c * y ^ 2)) ∧
      (∀ y : ℝ, 1 ≤ y →
        |iteratedDeriv k (fun t => 1 - (interfaceOrbit i.val).1 t) y| +
          |iteratedDeriv k (interfaceOrbit i.val).2 y| ≤ C * Real.exp (-c * y)) := by
  obtain ⟨_, hmK, d, A, hd, hA, hl⟩ := phase_formula m hm K hK
  obtain ⟨cL, CL, cR, CR, hcL, hCL, hcR, hCR, htrans⟩ :=
    transferred_bounds m hm K hK hmK hb hlo hd hA hl
  refine ⟨hmK, ?_⟩
  let I := {τ : Ioo (0 : ℝ) 4 // τ ∈ K}
  let β := fun i : I => i.val
  let Us := fun i : I => interfaceOrbit i.val
  have hU (i : I) : InterfaceSolution (β i) (Us i) :=
    ((interfaceOrbit_characterization (β i)).1 _).mpr rfl
  let c : ℝ := min cL cR / 2
  have hmin : 0 < min cL cR := lt_min hcL hcR
  have hc : 0 < c := div_pos hmin (by norm_num)
  have hccL : c < cL := by
    have hle := min_le_left cL cR
    dsimp only [c]
    linarith only [hmin, hle]
  have hccR : c < cR := by
    have hle := min_le_right cL cR
    dsimp only [c]
    linarith only [hmin, hle]
  have hsmooth (i : I) := InterfaceSmoothness.contDiff_infty_profiles (β i : ℝ)
    (Us i).1 (Us i).2 (hU i).1 (hU i).2.1
    (fun y => ⟨(hU i).2.2.1 y, (hU i).2.2.2.1 y⟩)
  have hbaseL : ∀ i : I, ∀ y ≤ -1,
      |(Us i).1 y| + |deriv (Us i).1 y| +
        |(Us i).2 y + Real.sqrt (β i : ℝ) * y| +
        |deriv (fun t => (Us i).2 t + Real.sqrt (β i : ℝ) * t) y| ≤
      CL * Real.exp (-cL * y ^ 2) := by
    intro i y hy
    have hd : deriv (fun t => (Us i).2 t + Real.sqrt (β i : ℝ) * t) y =
        deriv (Us i).2 y + Real.sqrt (β i : ℝ) := by
      simpa only [id_eq, mul_one] using
        ((hU i).2.1.differentiable (by norm_num) y).hasDerivAt.fun_add
          ((hasDerivAt_id y).const_mul (Real.sqrt (β i : ℝ))) |>.deriv
    rw [hd]
    exact (htrans i.val i.property).1 y hy
  have hbaseR : ∀ i : I, ∀ y ≥ 1,
      |1 - (Us i).1 y| + |deriv (fun t => 1 - (Us i).1 t) y| +
        |(Us i).2 y| + |deriv (Us i).2 y| ≤ CR * Real.exp (-cR * y) := by
    intro i y hy
    have hd : deriv (fun t => 1 - (Us i).1 t) y = -deriv (Us i).1 y := deriv_const_sub 1
    rw [hd, abs_neg]
    have hh := (htrans i.val i.property).2 y hy
    linarith only [hh]
  have hleftAll := InterfaceAllOrderLeft.exists_uniform_iterated_left_bound I
    (fun i => (β i : ℝ)) (fun i => (Us i).1) (fun i => (Us i).2)
    (fun i => ⟨(β i).property.1.le, (β i).property.2.le⟩)
    (fun i => (hsmooth i).1) (fun i => (hsmooth i).2)
    (fun i y => ⟨(hU i).2.2.1 y, (hU i).2.2.2.1 y⟩)
    cL CL hcL hCL hbaseL
  have hrightAll := InterfaceAllOrderRight.exists_uniform_iterated_right_bound I
    (fun i => (β i : ℝ)) (fun i => (Us i).1) (fun i => (Us i).2)
    (fun i => ⟨(β i).property.1.le, (β i).property.2.le⟩)
    (fun i => (hsmooth i).1) (fun i => (hsmooth i).2)
    (fun i y => ⟨(hU i).2.2.1 y, (hU i).2.2.2.1 y⟩)
    cR CR hcR hCR hbaseR
  refine ⟨c, hc, ?_⟩
  intro k
  obtain ⟨AL, hAL, hALbound⟩ := hleftAll k
  obtain ⟨AR, hAR, hARbound⟩ := hrightAll k
  obtain ⟨BL, hBL, hAbsorb⟩ :=
    GaussianPolynomialAbsorption.exists_slower_gaussian_bound (3 ^ k) hAL hccL
  have hBLle : BL ≤ BL + AR := by linarith only [hAR]
  have hARle : AR ≤ BL + AR := by linarith only [hBL]
  refine ⟨BL + AR, add_pos hBL hAR, ?_⟩
  intro i
  constructor
  · intro y hy
    calc
      |iteratedDeriv k (Us i).1 y| +
          |iteratedDeriv k (fun t => (Us i).2 t + Real.sqrt (β i : ℝ) * t) y| ≤
          AL * Real.sqrt (1 + y ^ 2) ^ (3 ^ k) * Real.exp (-cL * y ^ 2) := hALbound i y hy
      _ ≤ BL * Real.exp (-c * y ^ 2) := hAbsorb y
      _ ≤ (BL + AR) * Real.exp (-c * y ^ 2) :=
        mul_le_mul_of_nonneg_right hBLle (Real.exp_pos _).le
  · intro y hy
    have hy0 : 0 ≤ y := by linarith only [hy]
    have he : Real.exp (-cR * y) ≤ Real.exp (-c * y) := by
      apply Real.exp_le_exp.mpr
      have hp := mul_nonneg (sub_nonneg.mpr hccR.le) hy0
      nlinarith only [hp]
    calc
      |iteratedDeriv k (fun t => 1 - (Us i).1 t) y| +
          |iteratedDeriv k (Us i).2 y| ≤ AR * Real.exp (-cR * y) := hARbound i y hy
      _ ≤ AR * Real.exp (-c * y) := mul_le_mul_of_nonneg_left he hAR.le
      _ ≤ (BL + AR) * Real.exp (-c * y) :=
        mul_le_mul_of_nonneg_right hARle (Real.exp_pos _).le

end GiantVortex.Midpoint

end
