module

public import GiantVortex.PlanarEnergyIntegrability
public import GiantVortex.PlanarEnergyBoundary
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Planar integral identities for the canonical interface. This file does not
define s_beta, include radial minimizers, or close the manuscript's joint
radial/planar reduced-density lemma.
Unelaborated proof source; no compiler has been invoked. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace GiantVortex.PlanarEnergySurface

open PlanarEnergyLocal PlanarEnergyIntegrability PlanarEnergyBoundary

theorem canonical_hj_renormalized_integrals (β : Set.Ioo (0 : ℝ) 4) :
    let h := fun y : ℝ =>
      densityH (β : ℝ) ((interfaceOrbit β).1 y) (deriv (interfaceOrbit β).1 y)
    let j := fun y : ℝ =>
      densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
    let e := fun y : ℝ =>
      densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
        (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)
    (∫ y : ℝ, renorm ((β : ℝ) / 2) h y) =
        ∫ y : ℝ, renorm (β : ℝ) e y ∧
      2 * (∫ y : ℝ, renorm ((β : ℝ) / 2) j y) =
        ∫ y : ℝ, renorm (β : ℝ) e y := by
  let h := fun y : ℝ =>
    densityH (β : ℝ) ((interfaceOrbit β).1 y) (deriv (interfaceOrbit β).1 y)
  let j := fun y : ℝ =>
    densityJ (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
  let e := fun y : ℝ =>
    densityE (β : ℝ) ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y)
      (deriv (interfaceOrbit β).1 y) (deriv (interfaceOrbit β).2 y)
  let p := fun y : ℝ => (1 / 2 : ℝ) *
    ((interfaceOrbit β).2 y * deriv (interfaceOrbit β).2 y)
  let r := fun y : ℝ => renorm (β : ℝ) e y - renorm ((β : ℝ) / 2) h y
  have hInt := (canonical_renormalized_integrability β).1.1
  have eInt := (canonical_renormalized_integrability β).2.2.1
  have rInt : Integrable r := eInt.sub hInt
  have hp (y : ℝ) : HasDerivAt p (e y - h y) y := by
    have hd := (canonical_magnetic_product_hasDerivAt β y).const_mul (1 / 2 : ℝ)
    convert hd using 1
    dsimp only [e, h, densityE, densityH]
    ring
  have hpleft (y : ℝ) :
      HasDerivAt (fun t : ℝ => p t - ((β : ℝ) / 2) * t)
        (e y - h y - (β : ℝ) / 2) y := by
    simpa only [Pi.sub_def, id_eq, mul_one] using
      (hp y).sub ((hasDerivAt_id y).const_mul ((β : ℝ) / 2))
  have pTop : Tendsto p atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (canonical_right_product_zero β).const_mul (1 / 2 : ℝ)
  have pBot : Tendsto (fun y : ℝ => p y - ((β : ℝ) / 2) * y)
      atBot (𝓝 0) := by
    have ht := (canonical_left_product_remainder β).const_mul (1 / 2 : ℝ)
    simpa only [mul_zero] using ht.congr (fun y : ℝ => by dsimp only [p]; ring)
  have rLeft (y : ℝ) (hy : y < 0) : r y = e y - h y - (β : ℝ) / 2 := by
    have hym : y ∈ Iio (0 : ℝ) := Set.mem_Iio.mpr hy
    dsimp only [r, renorm]
    simp only [indicator_of_mem hym]
    ring
  have rRight (y : ℝ) (hy : 0 < y) : r y = e y - h y := by
    have hy0 : y ∉ Iio (0 : ℝ) := by
      show ¬ y < 0
      exact not_lt_of_ge hy.le
    dsimp only [r, renorm]
    simp only [indicator_of_notMem hy0, sub_zero]
  have leftInt : IntegrableOn
      (fun y : ℝ => e y - h y - (β : ℝ) / 2) (Iic (0 : ℝ)) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio
      (f := fun y : ℝ => e y - h y - (β : ℝ) / 2) (b := (0 : ℝ))
      enorm_ne_top).mpr
    exact rInt.integrableOn.congr_fun rLeft measurableSet_Iio
  have rightInt : IntegrableOn
      (fun y : ℝ => e y - h y) (Ioi (0 : ℝ)) :=
    rInt.integrableOn.congr_fun rRight measurableSet_Ioi
  have leftFTC := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _hy => hpleft y) leftInt pBot
  have rightFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y _hy => hp y) rightInt pTop
  have leftValue : (∫ y : ℝ in Iic 0, r y) = p 0 := by
    calc
      (∫ y : ℝ in Iic 0, r y) = ∫ y : ℝ in Iio 0, r y :=
        integral_Iic_eq_integral_Iio
      _ = ∫ y : ℝ in Iio 0, e y - h y - (β : ℝ) / 2 :=
        setIntegral_congr_fun measurableSet_Iio rLeft
      _ = ∫ y : ℝ in Iic 0, e y - h y - (β : ℝ) / 2 :=
        integral_Iic_eq_integral_Iio.symm
      _ = p 0 := by simpa only [mul_zero, sub_zero] using leftFTC
  have rightValue : (∫ y : ℝ in Ioi 0, r y) = -p 0 := by
    calc
      (∫ y : ℝ in Ioi 0, r y) = ∫ y : ℝ in Ioi 0, e y - h y :=
        setIntegral_congr_fun measurableSet_Ioi rRight
      _ = -p 0 := by simpa only [zero_sub] using rightFTC
  have rZero : (∫ y : ℝ, r y) = 0 := by
    rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic rInt,
      compl_Iic, leftValue, rightValue]
    ring
  have hEq :
      (∫ y : ℝ, renorm ((β : ℝ) / 2) h y) =
        ∫ y : ℝ, renorm (β : ℝ) e y := by
    have hdiff :
        (∫ y : ℝ, renorm (β : ℝ) e y) -
          (∫ y : ℝ, renorm ((β : ℝ) / 2) h y) = 0 := by
      rw [← integral_sub eInt hInt]
      exact rZero
    linarith only [hdiff]
  have jPoint (y : ℝ) :
      renorm (β : ℝ) e y = 2 * renorm ((β : ℝ) / 2) j y := by
    dsimp only [renorm, e, j]
    rw [canonical_energy_twice_j β y]
    by_cases hy : y ∈ Iio (0 : ℝ)
    · simp only [indicator_of_mem hy]
      ring
    · simp only [indicator_of_notMem hy, sub_zero]
  have jEq :
      2 * (∫ y : ℝ, renorm ((β : ℝ) / 2) j y) =
        ∫ y : ℝ, renorm (β : ℝ) e y := by
    calc
      2 * (∫ y : ℝ, renorm ((β : ℝ) / 2) j y) =
          ∫ y : ℝ, 2 * renorm ((β : ℝ) / 2) j y :=
        (integral_const_mul 2 _).symm
      _ = ∫ y : ℝ, renorm (β : ℝ) e y :=
        integral_congr_ae (Eventually.of_forall (fun y => (jPoint y).symm))
  exact ⟨hEq, jEq⟩

end GiantVortex.PlanarEnergySurface

end

