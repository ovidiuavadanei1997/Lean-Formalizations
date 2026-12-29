module

public import GiantVortex.HalfLineGaussianEnvelope
public import GiantVortex.InterfaceFirstOrderLeft
public import GiantVortex.InterfaceParameterWindow
public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! The physical interface orbit belongs to the auxiliary Gaussian space,
with its original affine phase and an explicit vanishing cutoff factor. -/

noncomputable section
public section
open Set
namespace GiantVortex.NonlinearLeft

theorem exists_uniform_reflected_orbit_jets
    (J : Set (Ioo (0:ℝ) 4)) (hJ : IsCompact J) {p : ℝ} (hp : 0 ≤ p) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ c : ℝ, c ≤ d →
      ∀ K : ℝ, ∀ hK : 1 ≤ K,
      let ha : -1 < K := by linarith only [hK]
      let E := HalfLineC1.Jet K (HalfLineGaussian.weight ha c p)
        (HalfLineGaussian.derivativeWeight ha c p)
      ∀ β ∈ J, ∃ φ g : E,
        (∀ x : Ici K,
          HalfLineC1.value φ x = (interfaceOrbit β).1 (-(x:ℝ)) ∧
          HalfLineC1.velocity φ x = -deriv (interfaceOrbit β).1 (-(x:ℝ)) ∧
          HalfLineC1.value g x = (interfaceOrbit β).2 (-(x:ℝ))-Real.sqrt (β:ℝ)*(x:ℝ) ∧
          HalfLineC1.velocity g x = -deriv (interfaceOrbit β).2 (-(x:ℝ))-Real.sqrt (β:ℝ)) ∧
        ‖φ‖+‖g‖ ≤ (4*A*Real.exp (-d*K^2))*(1+K)^(-p) := by
  obtain ⟨b,a,hb,ha,hba,hbβ⟩ := InterfaceParameterWindow.exists_common_bounds J hJ.closure
  obtain ⟨A,hA,hbound⟩ := InterfaceFirstOrderLeft.exists_uniform_first_order_left_bound hb ha hba
  let d := Real.sqrt (b/2)/4
  have hd : 0 < d := div_pos (Real.sqrt_pos.mpr (by linarith only [hb])) (by norm_num)
  refine ⟨d,A,hd,hA,?_⟩
  intro c hcd K hK hKa E β hβ
  have hU : InterfaceSolution β (interfaceOrbit β) :=
    ((interfaceOrbit_characterization β).1 _).mpr rfl
  have hφd (x : ℝ) : HasDerivAt (fun t => (interfaceOrbit β).1 (-t))
      (-deriv (interfaceOrbit β).1 (-x)) x := by
    simpa only [Function.comp_def,mul_neg_one] using
      ((hU.1.differentiable (by norm_num) (-x)).hasDerivAt.comp x
        (hasDerivAt_id x).neg)
  have hgd (x : ℝ) : HasDerivAt
      (fun t => (interfaceOrbit β).2 (-t)-Real.sqrt (β:ℝ)*t)
      (-deriv (interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ)) x := by
    simpa only [Function.comp_def,mul_neg_one,mul_one,id_eq] using
      (((hU.2.1.differentiable (by norm_num) (-x)).hasDerivAt.comp x
        (hasDerivAt_id x).neg).fun_sub ((hasDerivAt_id x).const_mul (Real.sqrt (β:ℝ))))
  have hφpc : Continuous (deriv (interfaceOrbit β).1) :=
    by simpa only [iteratedDeriv_one] using hU.1.continuous_iteratedDeriv 1 (by norm_num)
  have hΓpc : Continuous (deriv (interfaceOrbit β).2) :=
    by simpa only [iteratedDeriv_one] using hU.2.1.continuous_iteratedDeriv 1 (by norm_num)
  have hbnd (x : ℝ) (hx : x ∈ Ici K) :
      |(interfaceOrbit β).1 (-x)|+|deriv (interfaceOrbit β).1 (-x)|+
        |(interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ)*x|+
        |-deriv (interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ)| ≤ A*Real.exp (-d*x^2) := by
    have h := hbound β (hbβ β (subset_closure hβ)) _ hU (-x)
      (by linarith only [hK,show K ≤ x from hx])
    rw [show -deriv (interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ) =
      -(deriv (interfaceOrbit β).2 (-x)+Real.sqrt (β:ℝ)) by ring,abs_neg]
    simpa only [d,neg_sq,mul_neg,← sub_eq_add_neg] using h
  obtain ⟨φ,hφ,hnφ⟩ := HalfLineGaussian.exists_jet_of_gaussian_envelope
    (zero_le_one.trans hK) hcd hp hA.le
    (fun x _ => (hφd x).hasDerivWithinAt)
    ((hφpc.comp continuous_neg).neg.continuousOn)
    (fun x hx => by
      have h := hbnd x hx
      rw [abs_neg]
      constructor <;> linarith only [h,abs_nonneg ((interfaceOrbit β).1 (-x)),
        abs_nonneg (deriv (interfaceOrbit β).1 (-x)),
        abs_nonneg ((interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ)*x),
        abs_nonneg (-deriv (interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ))])
  obtain ⟨g,hg,hng⟩ := HalfLineGaussian.exists_jet_of_gaussian_envelope
    (zero_le_one.trans hK) hcd hp hA.le
    (fun x _ => (hgd x).hasDerivWithinAt)
    (((hΓpc.comp continuous_neg).neg.sub continuous_const).continuousOn)
    (fun x hx => by
      have h := hbnd x hx
      constructor <;> linarith only [h,abs_nonneg ((interfaceOrbit β).1 (-x)),
        abs_nonneg (deriv (interfaceOrbit β).1 (-x)),
        abs_nonneg ((interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ)*x),
        abs_nonneg (-deriv (interfaceOrbit β).2 (-x)-Real.sqrt (β:ℝ))])
  exact ⟨φ,g,fun x => ⟨(hφ x).1,(hφ x).2,(hg x).1,(hg x).2⟩,
    (add_le_add hnφ hng).trans_eq (by ring)⟩

end GiantVortex.NonlinearLeft
end
