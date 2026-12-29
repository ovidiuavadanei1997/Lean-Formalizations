module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.Compact
import GiantVortex.MidpointGaussian
import GiantVortex.MidpointClassification
import GiantVortex.GaussianPolynomialAbsorption
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform Gaussian bounds in midpoint coordinates before controlling the
phase. The estimate for the forcing is independent of the affine shift. -/
public section
open Set
namespace GiantVortex.Midpoint

private theorem gauge_upper {β : Ioo (0 : ℝ) 4} (m : ℝ) {y : ℝ} (hy : y ≤ 0) :
    (interfaceOrbit β).2 (y + m) ≤ (interfaceOrbit β).2 m + 2 * |y| := by
  let g := (interfaceOrbit β).2
  have hc : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hd (t : ℝ) : HasDerivAt (fun x => g x + 2 * x) (deriv g t + 2) t := by
    simpa only [mul_one] using ((hc.2.1.differentiable (by decide) t).hasDerivAt.fun_add
      ((hasDerivAt_id' t).const_mul 2))
  have hs : Real.sqrt (β : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [β.property.2]⟩
  have hm := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) (fun t => by
    rw [(hd t).deriv]
    have h : -Real.sqrt (β : ℝ) < deriv g t :=
      ((interfaceOrbit_characterization β).2.1 t).2.2.2.2.1
    linarith only [h, hs])
  rw [abs_of_nonpos hy]
  change g (y + m) ≤ g m + 2 * -y
  linarith only [hm (show y + m ≤ m by linarith only [hy])]

private theorem uniform_scalar (β : Ioo (0 : ℝ) 4) (m : ℝ) {c Y : ℝ} (hc : 0 < c)
    (hlo : ∀ t : ℝ, t ≤ -Y → c * |t| ≤ (interfaceOrbit β).2 (t + m)) :
    ∀ y ≤ 0, (interfaceOrbit β).1 (y + m) ≤
      Real.exp (c / 4 * (max Y (4 / c)) ^ 2) * Real.exp (-(c / 4) * y ^ 2) := by
  let U := interfaceOrbit β
  have hu : InterfaceSolution β U := ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hsign := (interfaceOrbit_characterization β).2.1
  let X := max Y (4 / c)
  have he := scalar_gaussian (β := β) (Y := Y) (Φ := fun z => U.1 (z + m))
    (Γ := fun z => U.2 (z + m)) hc (hu.1.comp (contDiff_id.add contDiff_const))
    (fun z => by rw [second_shift]; exact hu.2.2.1 _)
    (fun z => ⟨(hsign _).1, (hsign _).2.1⟩)
    (fun z hz => (mul_le_mul_of_nonneg_left (le_abs_self z) hc.le).trans (by
      rw [← abs_neg z]; exact hlo (-z) (neg_le_neg hz)))
  intro y hy
  rw [← Real.exp_add]
  by_cases h : X ≤ -y
  · have hh := he (-y) h
    rw [neg_neg, neg_sq] at hh
    exact hh.trans_eq (by congr 1; ring)
  · have hh : y ^ 2 ≤ X ^ 2 := by nlinarith only [hy, not_le.mp h]
    apply (hsign (y + m)).2.1.le.trans
    exact Real.one_le_exp_iff.mpr (by
      change 0 ≤ c / 4 * X ^ 2 + _
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hh)])

theorem shifted_envelope (m : Ioo (0 : ℝ) 4 → ℝ)
    {K : Set (Ioo (0 : ℝ) 4)} (hK : IsCompact K)
    (hgc : ContinuousOn (fun β => (interfaceOrbit β).2 (m β)) K)
    {c Y : ℝ} (hc : 0 < c)
    (hlo : ∀ β ∈ K, ∀ t : ℝ, t ≤ -Y → c * |t| ≤ (interfaceOrbit β).2 (t + m β)) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ β ∈ K, ∀ y ≤ 0,
      let f := (interfaceOrbit β).1 (y + m β)
      let g := (interfaceOrbit β).2 (y + m β)
      |f| + |2 * g * f ^ 2| ≤ A * Real.exp (-d * y ^ 2) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hgc
  let L := Real.exp (c / 4 * (max Y (4 / c)) ^ 2)
  have hL : 0 < L := Real.exp_pos _
  obtain ⟨A, hA, hslow⟩ := GaussianPolynomialAbsorption.exists_slower_gaussian_bound 1
    (c := c/4) (d := c/8) (A := (5 + 2 * |M|) * L) (by positivity) (by linarith)
  refine ⟨c/8, A, by positivity, hA, fun β hβ y hy => ?_⟩
  intro f g
  have hs := (interfaceOrbit_characterization β).2.1 (y + m β)
  have hf : 0 < f := hs.1
  have hg : 0 < g := hs.2.2.2.1
  have hf1 : f < 1 := hs.2.1
  have hf2 : f ≤ L * Real.exp (-(c/4) * y ^ 2) := uniform_scalar β (m β) hc (hlo β hβ) y hy
  have hg1 : g ≤ |M| + 2 * |y| := by
    have hh := hM β hβ
    rw [Real.norm_eq_abs] at hh
    exact (gauge_upper (β := β) (m β) hy).trans
      (add_le_add_left ((le_abs_self _).trans (hh.trans (le_abs_self _))) _)
  let Z := Real.sqrt (1 + y ^ 2)
  have hZ : 1 ≤ Z := Real.one_le_sqrt.mpr (by nlinarith)
  have hyZ : |y| ≤ Z := Real.abs_le_sqrt (by linarith)
  have hp : 1 + 2 * g ≤ (5 + 2 * |M|) * Z := by
    nlinarith only [hg1, hZ, hyZ, mul_nonneg (abs_nonneg M) (sub_nonneg.mpr hZ)]
  rw [abs_of_pos hf, abs_of_pos (by positivity : 0 < 2 * g * f ^ 2)]
  calc
    _ ≤ (1 + 2 * g) * f := by
      have hx : 0 ≤ f - f ^ 2 := by nlinarith only [hf, hf1]
      nlinarith only [mul_nonneg hg.le hx]
    _ ≤ ((5 + 2 * |M|) * Z) * (L * Real.exp (-(c/4) * y ^ 2)) :=
      mul_le_mul hp hf2 hf.le (by positivity)
    _ ≤ _ := by convert hslow y using 1; unfold Z; ring

end GiantVortex.Midpoint
end
