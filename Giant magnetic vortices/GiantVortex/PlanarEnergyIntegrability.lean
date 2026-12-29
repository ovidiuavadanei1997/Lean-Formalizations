module

public import GiantVortex.PlanarEnergyBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PlanarEnergyIntegrability

open PlanarEnergyLocal PlanarEnergyBounds

/-- Literal subtraction of a constant background on the negative half-line.
This generic operation makes no assertion of integrability or convergence. -/
@[expose] noncomputable def renorm (a : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  f y - (Iio (0 : ℝ)).indicator (fun _ : ℝ => a) y

theorem renorm_measurable {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (renorm a f) :=
  hf.sub (measurable_const.indicator measurableSet_Iio)

/-- A generic conditional calculus lemma. The Gaussian left envelope and
exponential right envelope are real hypotheses of THIS ordinary helper;
they must be produced before its use for a physical density. -/
theorem integrable_renorm_and_first_moment
    {f : ℝ → ℝ} (hf : Continuous f) (a c d C D : ℝ)
    (hc : 0 < c) (hd : 0 < d)
    (hleft : ∀ y : ℝ, y ≤ -1 →
      |f y - a| ≤ C * Real.exp (-c * y ^ 2))
    (hright : ∀ y : ℝ, 1 ≤ y →
      |f y| ≤ D * Real.exp (-d * y)) :
    Integrable (renorm a f) ∧
      Integrable (fun y : ℝ => y * renorm a f y) := by
  have hm := renorm_measurable hf.measurable a
  have hleft0 : IntegrableOn (renorm a f) (Iic (-1 : ℝ)) := by
    apply ((integrable_exp_neg_mul_sq hc).const_mul C).integrableOn.mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have hy' : y ≤ -1 := hy
    have hy0 : y ∈ Iio (0 : ℝ) :=
      Set.mem_Iio.mpr (lt_of_le_of_lt hy' (by norm_num))
    simpa only [Real.norm_eq_abs, renorm, indicator_of_mem hy0] using hleft y hy'
  have hleft1 : IntegrableOn (fun y : ℝ => y * renorm a f y) (Iic (-1 : ℝ)) := by
    apply ((integrable_mul_exp_neg_mul_sq hc).norm.const_mul C).integrableOn.mono'
      (measurable_id.mul hm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    have hy' : y ≤ -1 := hy
    have hy0 : y ∈ Iio (0 : ℝ) :=
      Set.mem_Iio.mpr (lt_of_le_of_lt hy' (by norm_num))
    calc
      ‖y * renorm a f y‖ = |y| * |f y - a| := by
        simp only [Real.norm_eq_abs, abs_mul, renorm, indicator_of_mem hy0]
      _ ≤ |y| * (C * Real.exp (-c * y ^ 2)) :=
        mul_le_mul_of_nonneg_left (hleft y hy') (abs_nonneg y)
      _ = C * ‖y * Real.exp (-c * y ^ 2)‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        ring
  have hrightExp : IntegrableOn
      (fun y : ℝ => Real.exp (-d * y)) (Ici (1 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -d) (by linarith) 0).mono_set
      (fun y hy => by change 1 ≤ y at hy; change 0 < y; linarith)
  have hrightMoment : IntegrableOn
      (fun y : ℝ => y * Real.exp (-d * y)) (Ici (1 : ℝ)) := by
    have hh := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (1 : ℝ)) (b := d)
      (by norm_num) (by norm_num) hd
    simp only [Real.rpow_one] at hh
    exact hh.mono_set
      (fun y hy => by change 1 ≤ y at hy; change 0 < y; linarith)
  have hright0 : IntegrableOn (renorm a f) (Ici (1 : ℝ)) := by
    apply (hrightExp.const_mul D).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hy' : 1 ≤ y := hy
    have hy0 : y ∉ Iio (0 : ℝ) := by
      show ¬ y < 0
      exact not_lt_of_ge (le_trans (by norm_num) hy')
    simpa only [Real.norm_eq_abs, renorm, indicator_of_notMem hy0, sub_zero]
      using hright y hy'
  have hright1 : IntegrableOn (fun y : ℝ => y * renorm a f y) (Ici (1 : ℝ)) := by
    apply (hrightMoment.const_mul D).mono'
      (measurable_id.mul hm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hy' : 1 ≤ y := hy
    have hy0 : y ∉ Iio (0 : ℝ) := by
      show ¬ y < 0
      exact not_lt_of_ge (le_trans (by norm_num) hy')
    have hypos : 0 ≤ y := le_trans (by norm_num) hy'
    calc
      ‖y * renorm a f y‖ = y * |f y| := by
        simp only [Real.norm_eq_abs, abs_mul, renorm, indicator_of_notMem hy0,
          sub_zero, abs_of_nonneg hypos]
      _ ≤ y * (D * Real.exp (-d * y)) :=
        mul_le_mul_of_nonneg_left (hright y hy') hypos
      _ = D * (y * Real.exp (-d * y)) := by ring
  have hmid0 : IntegrableOn (renorm a f) (Icc (-1 : ℝ) 1) :=
    hf.integrableOn_Icc.sub
      ((continuous_const : Continuous (fun _ : ℝ => a)).integrableOn_Icc.indicator
        measurableSet_Iio)
  have hmid1 : IntegrableOn (fun y : ℝ => y * renorm a f y) (Icc (-1 : ℝ) 1) := by
    apply hmid0.bdd_mul continuous_id.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy' : (-1 : ℝ) ≤ y ∧ y ≤ 1 := hy
    have hnorm : ‖y‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr hy'
    simpa only [id_eq] using hnorm
  have hcover : Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ici (1 : ℝ) = univ := by
    ext y
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases hy : y ≤ -1
    · exact Or.inl (Or.inl hy)
    by_cases hy1 : y ≤ 1
    · exact Or.inl (Or.inr ⟨by linarith, hy1⟩)
    · exact Or.inr (by linarith)
  constructor
  · rw [← integrableOn_univ, ← hcover, integrableOn_union, integrableOn_union]
    exact ⟨⟨hleft0, hmid0⟩, hright0⟩
  · rw [← integrableOn_univ, ← hcover, integrableOn_union, integrableOn_union]
    exact ⟨⟨hleft1, hmid1⟩, hright1⟩

/-- This ordinary canonical conclusion has only the valid coupling parameter
as an input. All density-envelope hypotheses are actually supplied above. -/
theorem canonical_renormalized_integrability (β : Set.Ioo (0 : ℝ) 4) :
    let h := fun y : ℝ =>
      densityH (β : ℝ) ((interfaceOrbit β).1 y) (deriv (interfaceOrbit β).1 y)
    let j := fun y : ℝ =>
      densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
    let e := fun y : ℝ =>
      densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
        (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)
    (Integrable (renorm ((β : ℝ) / 2) h) ∧
      Integrable (fun y : ℝ => y * renorm ((β : ℝ) / 2) h y)) ∧
    (Integrable (renorm ((β : ℝ) / 2) j) ∧
      Integrable (fun y : ℝ => y * renorm ((β : ℝ) / 2) j y)) ∧
    (Integrable (renorm (β : ℝ) e) ∧
      Integrable (fun y : ℝ => y * renorm (β : ℝ) e y)) := by
  obtain ⟨c, C, hc, _hC, hleft⟩ := canonical_left_density_envelope β
  obtain ⟨d, D, hd, _hD, hright⟩ := canonical_right_density_envelope β
  obtain ⟨hEcont, hHcont, hJcont⟩ := canonical_densities_continuous β
  refine ⟨?_, ?_, ?_⟩
  · apply integrable_renorm_and_first_moment hHcont ((β : ℝ) / 2)
      c d C D hc hd
    · intro y hy
      have hh := hleft y hy
      linarith only [hh,
        abs_nonneg (densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) - (β : ℝ) / 2),
        abs_nonneg (densityE (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).2 y) - (β : ℝ))]
    · intro y hy
      have hh := hright y hy
      linarith only [hh,
        abs_nonneg (densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)),
        abs_nonneg (densityE (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).2 y))]
  · apply integrable_renorm_and_first_moment hJcont ((β : ℝ) / 2)
      c d C D hc hd
    · intro y hy
      have hh := hleft y hy
      linarith only [hh,
        abs_nonneg (densityH (β : ℝ) ((interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).1 y) - (β : ℝ) / 2),
        abs_nonneg (densityE (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).2 y) - (β : ℝ))]
    · intro y hy
      have hh := hright y hy
      linarith only [hh,
        abs_nonneg (densityH (β : ℝ) ((interfaceOrbit β).1 y) (deriv (interfaceOrbit β).1 y)),
        abs_nonneg (densityE (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) (deriv (interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).2 y))]
  · apply integrable_renorm_and_first_moment hEcont (β : ℝ)
      c d C D hc hd
    · intro y hy
      have hh := hleft y hy
      linarith only [hh,
        abs_nonneg (densityH (β : ℝ) ((interfaceOrbit β).1 y)
          (deriv (interfaceOrbit β).1 y) - (β : ℝ) / 2),
        abs_nonneg (densityJ (β : ℝ) ((interfaceOrbit β).1 y)
          ((interfaceOrbit β).2 y) - (β : ℝ) / 2)]
    · intro y hy
      have hh := hright y hy
      linarith only [hh,
        abs_nonneg (densityH (β : ℝ) ((interfaceOrbit β).1 y) (deriv (interfaceOrbit β).1 y)),
        abs_nonneg (densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y))]

end GiantVortex.PlanarEnergyIntegrability

end

