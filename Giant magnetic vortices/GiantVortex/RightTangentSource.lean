module

public import GiantVortex.RightTangentData
import GiantVortex.RightComparisonCubic
import Mathlib.Tactic.Ring

/-! The derivative of the actual scaled source at the interface, with the
constant masses restored. The Higgs variation in physical variables is
the negative of the defect variation. -/

noncomputable section
public section
open Set Filter GiantVortex.PairedHalfLineC2
open scoped Topology
namespace GiantVortex.RightTail

variable {β : Ioo (0 : ℝ) 4} {K : Ioi (0 : ℝ)}

private theorem gauge_identity (G P x z : ℝ) :
    let Q := fun g h : ℝ => -4*g*h + 2*g*h^2
    2*x + ((2/3)*(Q (G+x) (1-P+z) - Q (G-x) (1-P-z)) -
      (1/12)*(Q (G+2*x) (1-P+2*z) - Q (G-2*x) (1-P-2*z))) =
      4*G*P*(-z) + 2*P^2*x := by
  ring

private theorem higgs_identity (b G P x z : ℝ) :
    let Q := fun g h : ℝ => -(g^2 - g^2*h + 3*b*h^2 - b*h^3);
    -(2*b*z + ((2/3)*(Q (G+x) (1-P+z) - Q (G-x) (1-P-z)) -
      (1/12)*(Q (G+2*x) (1-P+2*z) - Q (G-2*x) (1-P-2*z)))) =
      (G^2 + b*(3*P^2-1))*(-z) + 2*G*P*x := by
  ring

open scoped BoundedContinuousFunction

private def rowEval (K : Ioi (0:ℝ)) (q : ℝ) (y : Ici (K:ℝ)) :
    (Ici (K:ℝ) →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun f := force K q f y
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := mul_assoc _ _ _

private theorem unscale {q a : ℝ} {y : Ici (K : ℝ)} {f : Ici (K : ℝ) →ᵇ ℝ}
    (h : f y = Real.exp (q * (y:ℝ)) * a) : rowEval K q y f = a := by
  have he : (⟨max (K : ℝ) (y:ℝ), le_max_left _ _⟩ : Ici (K:ℝ)) = y :=
    Subtype.ext (max_eq_right y.property)
  change force K q f y = a
  rw [force, he, h, neg_mul, mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem source_jacobi {ρ : ℝ} {S : ExteriorC2Space β K → Forcing K}
    (hS : ContDiff ℝ 2 S) (hs : scaled ρ S) {u : ExteriorC2Space β K} (hu : atInterface u)
    (w : ExteriorC2Space β K) (y : Ici (K:ℝ)) :
    let P := (interfaceOrbit β).1 y
    let G := (interfaceOrbit β).2 y
    let x := fieldG w 0 y
    let z := fieldH w 0 y
    let f := d1 S u w
    2*x + force K (Real.sqrt 2 + ρ) f.1 y = 4*G*P*(-z) + 2*P^2*x ∧
    -(2*(β:ℝ)*z + force K (Real.sqrt (2*(β:ℝ)) + ρ) f.2 y) =
      (G^2 + (β:ℝ)*(3*P^2-1))*(-z) + 2*G*P*x := by
  intro P G x z f
  change 2*x + rowEval K (Real.sqrt 2 + ρ) y f.1 = _ ∧
    -(2*(β:ℝ)*z + rowEval K (Real.sqrt (2*(β:ℝ)) + ρ) y f.2) = _
  have hw : (2:ℝ) • w = w+w := two_smul ℝ w
  rw [show f = _ from scaled_d1 hS hs u w, hw]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,map_sub,map_smul,smul_eq_mul,
    fun v => unscale (hs v y).1,fun v => unscale (hs v y).2,
    fun v v' => (exterior_fields_add v v' 0 y).1,fun v v' => (exterior_fields_add v v' 0 y).2,
    fun v v' => (exterior_fields_sub v v' 0 y).1,fun v v' => (exterior_fields_sub v v' 0 y).2,
    (hu y).1,(hu y).2.1,← two_mul]
  exact ⟨gauge_identity G P x z,higgs_identity (β:ℝ) G P x z⟩

end GiantVortex.RightTail
end
