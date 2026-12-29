module

public import GiantVortex.LeftlineCoupledModeUniformErrorsV1
public import GiantVortex.LeftlineCoupledFamilyContinuityV1
public import GiantVortex.LeftlineRatioLimitTransportV1
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual coupled families from the same common-ray data and actual
operators. Common error constants precede parameters and all selected
states. Joint positions come from exact operator formulas; actual ODE jets
then produce joint velocities, including the endpoint. -/

public section

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace GiantVortex.SourceCoupledModeFamily

open WeberActualModelKernel PrivateGaussianMoments
open LeftlineDampedScalarRowV1 DampedMagneticGreen

/-- Natural common data and the ACTUAL operator fixed point produce a
jointly continuous four-state family, with common Gaussian/cubic errors.
No coupled state, its derivative, its continuity or its asymptotics is input. -/
theorem exists_actual_coupled_mode_family
    {A : Type*} [TopologicalSpace A] {Y klo L B Up Up1 CD CK Q δ : ℝ}
    (hklo : 0 < klo) (hY : 1 ≤ Y) (hL : 0 < L) (hB : 0 ≤ B)
    (hUp : 0 ≤ Up) (hUp1 : 0 ≤ Up1) (hCD : 0 ≤ CD)
    (hCK : 0 ≤ CK) (hδ : 0 < δ)
    (k : A → ℝ) (hk : ∀ b, k b ∈ Icc klo 2)
    (D E V c dc r h0 p p1 q σ : A → C(Iic (-Y), ℝ))
    (hDj : Continuous (fun z : A × Iic (-Y) => D z.1 z.2))
    (hpj : Continuous (fun z : A × Iic (-Y) => p z.1 z.2))
    (hVj : Continuous (fun z : A × Iic (-Y) => V z.1 z.2))
    (hcj : Continuous (fun z : A × Iic (-Y) => c z.1 z.2))
    (hdcj : Continuous (fun z : A × Iic (-Y) => dc z.1 z.2))
    (hrj : Continuous (fun z : A × Iic (-Y) => r z.1 z.2))
    (hcut1 : (max |4 * ((klo - 1) / 2)| |4 * (1 / 2 : ℝ)| + 2) / (2 * klo) ≤ Y ^ 2)
    (hcut2 : (max |2 * ((klo - 1) / 2) - 1| |2 * (1 / 2 : ℝ) - 1| + 2) / klo ≤ Y ^ 2)
    (hD : ∀ b y, HasDerivWithinAt (clamp (D b)) (E b y) (Iic (-Y)) y.val)
    (hE : ∀ b y, HasDerivWithinAt (clamp (E b)) (V b y * D b y) (Iic (-Y)) y.val)
    (hpjet : ∀ b y, HasDerivWithinAt (clamp (p b)) (p1 b y) (Iic (-Y)) y.val)
    (hp1jet : ∀ b y, HasDerivWithinAt (clamp (p1 b)) (h0 b y) (Iic (-Y)) y.val)
    (hDpos : ∀ b y, 0 < D b y) (hppos : ∀ b y, 0 < p b y)
    (hqpos : ∀ b y, 0 ≤ q b y) (hhpos : ∀ b y, 0 ≤ h0 b y)
    (hqD : ∀ b y, q b y * D b y = c b y * p b y)
    (hdcD : ∀ b y, dc b y * D b y = h0 b y)
    (hfeedback : ∀ b y, σ b y * h0 b y = r b y * p b y)
    (hh0 : ∀ b, IntegrableOn (clamp (h0 b)) (Iic (-Y)))
    (hth0 : ∀ b, IntegrableOn (fun t : ℝ => t * clamp (h0 b) t) (Iic (-Y)))
    (hpform : ∀ b (y : Iic (-Y)), p b y = ∫ t : ℝ in Iic y.val, (y.val - t) * clamp (h0 b) t)
    (hp1form : ∀ b (y : Iic (-Y)), p1 b y = ∫ t : ℝ in Iic y.val, clamp (h0 b) t)
    (hLower : ∀ b (y : Iic (-Y)), L * density ((k b - 1) / 2) (k b / 2) (-y.val) ≤ D b y)
    (hForce : ∀ b y, |D b y * c b y * p b y| ≤ B * density (4 * ((k b - 1) / 2)) (2 * k b) (-y.val))
    (hpupper : ∀ b (y : Iic (-Y)), p b y ≤ Up * density (k b - 2) (k b) (-y.val))
    (hp1upper : ∀ b (y : Iic (-Y)), p1 b y ≤ Up1 * density (k b - 1) (k b) (-y.val))
    (hbase : ∀ b (y : Iic (-Y)),
      |E b y / D b y - (k b * (-y.val) - ((k b - 1) / 2) / (-y.val))| ≤ CD / (-y.val) ^ 3)
    (hK : ∀ b x t, x ≤ -Y → t ≤ -Y → kernel (D b) x t ≤ CK)
    (hqGaussian : ∀ b t, t ≤ -Y → |clamp (q b) t| ≤ Q * exp (-(2 * δ) * t ^ 2))
    (hDnorm : ∀ b, Tendsto (fun y : Iic (-Y) => D b y /
      (rpow |y.val| ((k b - 1) / 2) * exp (-k b * y.val ^ 2 / 2)))
      (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)))
    (S H M : A → (Ici Y →ᵇ ℝ) →L[ℝ] (Ici Y →ᵇ ℝ)) (hS : Continuous S)
    (hSform : ∀ b (F : Ici Y →ᵇ ℝ) (s : Ici Y), S b F s =
      ∫ t : ℝ in Ici 0, dampedScalarRow (D b) (q b) δ s (projIci 0 t) * F (projIci Y (Y + t)))
    (hHform : ∀ b (F : Ici Y →ᵇ ℝ) (s : Ici Y), H b F s =
      ∫ t : ℝ in Ici 0, dampedMagneticRow hY (h0 b) (p b) (hppos b) δ s (projIci 0 t) * F (projIci Y (Y + t)))
    (hMform : ∀ b (F : Ici Y →ᵇ ℝ) (s : Ici Y), M b F s =
      (clamp (σ b) (-s.val) * exp (δ * s.val ^ 2)) * F s)
    (hSnorm : ∀ b, ‖S b‖ ≤ (1 / 4 : ℝ)) (hMnorm : ∀ b, ‖M b‖ ≤ (1 / 4 : ℝ))
    (u : A → Ici Y →ᵇ ℝ) (hu : Continuous u) (hupos : ∀ b s, 0 ≤ u b s)
    (hunorm : ∀ b, ‖u b‖ ≤ (4 / 3 : ℝ))
    (hufp : ∀ b, u b = 1 + H b ((S b + M b) (u b))) :
    ∃ ce Ce : ℝ, ce = klo / 4 ∧ 0 < ce ∧ 0 < Ce ∧
      ∃ ξ ξp ψ ψp : A → C(Iic (-Y), ℝ),
        Continuous (fun z : A × Iic (-Y) => ξ z.1 z.2) ∧
        Continuous (fun z : A × Iic (-Y) => ξp z.1 z.2) ∧
        Continuous (fun z : A × Iic (-Y) => ψ z.1 z.2) ∧
        Continuous (fun z : A × Iic (-Y) => ψp z.1 z.2) ∧
        Continuous (fun z : A × Iic (-Y) =>
          (![1, ψ z.1 z.2 / ξ z.1 z.2, ξp z.1 z.2 / ξ z.1 z.2,
            ψp z.1 z.2 / ξ z.1 z.2] : Fin 4 → ℝ)) ∧
        ∀ b,
          (∀ y, HasDerivWithinAt (clamp (ξ b)) (ξp b y) (Iic (-Y)) y.val ∧
            HasDerivWithinAt (clamp (ψ b)) (ψp b y) (Iic (-Y)) y.val ∧
            HasDerivWithinAt (clamp (ξp b)) (V b y * ξ b y + c b y * ψ b y) (Iic (-Y)) y.val ∧
            HasDerivWithinAt (clamp (ψp b)) (dc b y * ξ b y + r b y * ψ b y) (Iic (-Y)) y.val) ∧
          Tendsto (fun y : Iic (-Y) => ξ b y / D b y)
            (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) ∧
          Tendsto (fun y : Iic (-Y) => ξ b y /
            (rpow |y.val| ((k b - 1) / 2) * exp (-k b * y.val ^ 2 / 2)))
            (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (1 : ℝ)) ∧
          Tendsto (ψ b) (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
          Tendsto (ψp b) (comap (fun y : Iic (-Y) => y.val) atBot) (𝓝 (0 : ℝ)) ∧
          ∀ y : Iic (-Y), D b y ≤ ξ b y ∧ 0 < ξ b y ∧
            ξ b y / D b y = 1 + exp (-δ * y.val ^ 2) * S b (u b) (projIci Y (-y.val)) ∧
            ψ b y = p b y * u b (projIci Y (-y.val)) ∧
            |ψ b y / ξ b y| + |ψp b y / ξ b y| ≤ Ce * exp (-ce * y.val ^ 2) ∧
            |ξp b y / ξ b y - (k b * (-y.val) - ((k b - 1) / 2) / (-y.val))| ≤ Ce / (-y.val) ^ 3 := by
  classical
  obtain ⟨ce, Ce, hce, hcepos, hCe, herr⟩ :=
    CoupledModeErrorBounds.exists_common_actual_coupled_modes_with_errors
      hklo hL hB hUp hUp1 hCD hCK hδ
  have hmodes (b : A) := herr (k b) (hk b) Y hY hcut1 hcut2
    (D b) (E b) (V b) (c b) (dc b) (r b) (h0 b) (p b) (p1 b) (q b) (σ b)
    (hD b) (hE b) (hpjet b) (hp1jet b) (hDpos b) (hppos b) (hqpos b) (hhpos b)
    (hqD b) (hdcD b) (hfeedback b) (hh0 b) (hth0 b) (hpform b) (hp1form b)
    (hLower b) (hForce b) (hpupper b) (hp1upper b) (hbase b) (hK b) (hqGaussian b)
    (S b) (H b) (M b) (hSform b) (hHform b) (hMform b) (hSnorm b) (hMnorm b)
    (u b) (hupos b) (hunorm b) (hufp b)
  choose ξ ξp ψ ψp hmode using hmodes
  have hpos (b : A) (y : Iic (-Y)) : 0 < ξ b y := (hmode b).2.2.2.2.1 y |>.2
  have hξform (b : A) (y : Iic (-Y)) : ξ b y = D b y *
      (1 + exp (-δ * y.val ^ 2) * S b (u b) (projIci Y (-y.val))) := by
    exact (div_eq_iff (hDpos b y).ne').mp ((hmode b).2.2.2.2.2.1 y).1 |>.trans (mul_comm _ _)
  have hψform (b : A) (y : Iic (-Y)) : ψ b y = p b y * u b (projIci Y (-y.val)) :=
    ((hmode b).2.2.2.2.2.1 y).2
  obtain ⟨hξj, hψj⟩ := LeftlineCoupledFamilyContinuityV1.positions_joint_continuous
    δ D p ξ ψ hDj hpj S hS u hu hξform hψform
  obtain ⟨hξpj, hψpj⟩ := LeftlineCoupledFamilyContinuityV1.velocities_joint_continuous
    ξ ξp ψ ψp V c dc r hξj hψj hVj hcj hdcj hrj (fun b => (hmode b).1)
  have hstate := LeftlineCoupledFamilyContinuityV1.normalized_cauchy_state_joint_continuous
    ξ ξp ψ ψp hξj hξpj hψj hψpj hpos
  refine ⟨ce, Ce, hce, hcepos, hCe, ξ, ξp, ψ, ψp, hξj, hξpj, hψj, hψpj, hstate, ?_⟩
  intro b
  have hphysical := LeftlineRatioLimitTransportV1.reference_limit_of_profile_ratio
    (fun y : Iic (-Y) => ξ b y) (fun y : Iic (-Y) => D b y)
    (fun y : Iic (-Y) => rpow |y.val| ((k b - 1) / 2) * exp (-k b * y.val ^ 2 / 2))
    (fun y => (hDpos b y).ne') (hmode b).2.1 (hDnorm b)
  refine ⟨(hmode b).1, (hmode b).2.1, hphysical, (hmode b).2.2.1, (hmode b).2.2.2.1, ?_⟩
  intro y
  exact ⟨((hmode b).2.2.2.2.1 y).1, hpos b y,
    ((hmode b).2.2.2.2.2.1 y).1, hψform b y,
    ((hmode b).2.2.2.2.2.2 y).1, ((hmode b).2.2.2.2.2.2 y).2⟩

end GiantVortex.SourceCoupledModeFamily

end
