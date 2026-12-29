module

public import GiantVortex.Frozen.InterfaceNonlinearRemainderV1
public import GiantVortex.PolynomialRemainderEstimates
public import GiantVortex.IntervalContinuousLp
public import GiantVortex.LeftlineInterfaceBackgroundJointContinuityV1
import Mathlib.Tactic.FunProp

/-! The actual interface remainder on the full H² space and uniform coefficient bounds. -/

noncomputable section
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GiantVortex.InterfaceRemainder
open IntervalH2Analysis PolynomialRemainderEstimates
local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {a b : ℝ}

/-- Identification with the generic polynomial retains all eight signed terms. -/
theorem eq_polynomial (β : P) (y : ℝ) (z : E) :
    interfaceNonlinearRemainder β y z =
      polynomial β ((interfaceOrbit β).1 y) ((interfaceOrbit β).2 y) z := rfl

/-- Pointwise continuity for the actual canonical background. -/
theorem continuous_remainder (β : P) :
    Continuous (fun p : ℝ × E => interfaceNonlinearRemainder β p.1 p.2) := by
  have hs : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  exact continuous_polynomial continuous_const (hs.1.continuous.comp continuous_fst)
    (hs.2.1.continuous.comp continuous_fst) continuous_snd

/-- The literal pointwise remainder of the continuous value representative. -/
def window (hab : a < b) (β : P) (u : IntervalH2 E a b) : C(Icc a b, E) :=
  ⟨fun x => interfaceNonlinearRemainder β x (representative hab 0 u x),
    (continuous_remainder β).comp (continuous_subtype_val.prodMk
      (representative hab 0 u).continuous)⟩

/-- The actual nonlinear map to L², on every element of the full H² domain. -/
def toLp (hab : a < b) (β : P) (u : IntervalH2 E a b) :
    Lp E 2 (volume.restrict (Icc a b)) := continuousToLp hab 2 (window hab β u)

/-- Its values agree a.e. with the exact public polynomial, with no regularity restriction. -/
theorem coeFn_toLp (hab : a < b) (β : P) (u : IntervalH2 E a b) :
    ∀ᵐ x ∂volume.restrict (Icc a b), ∀ hx : x ∈ Icc a b,
      toLp hab β u x = interfaceNonlinearRemainder β x (representative hab 0 u ⟨x, hx⟩) := by
  filter_upwards [coeFn_continuousToLp hab 2 (window hab β u)] with x hx
  intro hm
  exact hx.trans (extend_apply hab _ ⟨x, hm⟩)

@[simp] theorem remainder_zero (β : P) (y : ℝ) : interfaceNonlinearRemainder β y 0 = 0 := by
  ext i
  fin_cases i <;> simp [interfaceNonlinearRemainder]

@[simp] theorem toLp_zero (hab : a < b) (β : P) : toLp hab β 0 = 0 := by
  have he : window hab β 0 = 0 := by
    ext x i
    have h : representative hab 0 (0 : IntervalH2 E a b) = 0 :=
      (representativeCLM hab 0).map_zero
    change interfaceNonlinearRemainder β x (representative hab 0 0 x) i = 0
    rw [h]
    exact congrArg (fun z : E => z i) (remainder_zero β x)
  unfold toLp
  rw [he, map_zero]

/-- The coefficient bound is chosen before the parameter and spatial point. -/
theorem exists_uniform_bound (J : Set P) (hJ : IsCompact J) (a b T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : J, ∀ x : Icc a b,
      bound β.val ((interfaceOrbit β.val).1 x) ((interfaceOrbit β.val).2 x) T ≤ B := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hJ' : IsCompact (closure J) := by simpa only [hJ.isClosed.closure_eq] using hJ
  have hp : Continuous (fun z : J × Icc a b => (interfaceOrbit z.1.val).1 z.2) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.scalar_joint_continuous J hJ').comp
      (continuous_fst.prodMk continuous_snd.subtype_val)
  have hg : Continuous (fun z : J × Icc a b => (interfaceOrbit z.1.val).2 z.2) :=
    (LeftlineInterfaceBackgroundJointContinuityV1.gauge_joint_continuous J hJ').comp
      (continuous_fst.prodMk continuous_snd.subtype_val)
  have hc : Continuous (fun z : J × Icc a b =>
      bound z.1.val ((interfaceOrbit z.1.val).1 z.2) ((interfaceOrbit z.1.val).2 z.2) T) := by
    unfold bound
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro β x
  exact (le_abs_self _).trans ((show |bound β.val ((interfaceOrbit β.val).1 x) ((interfaceOrbit β.val).2 x) T| ≤ M from hM (β, x) (mem_univ _)).trans (by linarith only [le_abs_self M]))

end GiantVortex.InterfaceRemainder
end
