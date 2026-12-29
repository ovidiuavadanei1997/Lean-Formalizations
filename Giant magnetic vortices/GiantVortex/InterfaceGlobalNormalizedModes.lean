module

public import GiantVortex.InterfaceJostGlobalModeFacts
public import GiantVortex.CoupledJostModeJetContinuity
public import GiantVortex.InterfaceJacobiBasics
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One actual global normalized Jacobi family, constructed at a single
initial ray before every later Cauchy time. No raw spanning is presumed. -/

public section

open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction ContDiff

namespace GiantVortex.InterfaceGlobalNormalizedModes

open InterfaceJostGlobalExtension InterfaceJostGlobalModeFacts InterfaceSpectralRates

local notation "P" => Ioo (0 : ℝ) 4
local notation "E" => (Fin 4 → ℝ)

private def delta (j i : Fin 2) : ℝ := if i = j then 1 else 0

private theorem state_error_eq (m : Fin 2 → ℝ) (j : Fin 2)
    (x v : Fin 2 → ℝ) (y : ℝ) :
    (![x 0,x 1,v 0,v 1] : E) - Real.exp (-m j * y) •
      ![delta j 0,delta j 1,-m 0 * delta j 0,-m 1 * delta j 1] =
    ![x 0 - delta j 0 * Real.exp (-m 0*y),
      x 1 - delta j 1 * Real.exp (-m 1*y),
      v 0 - (-(delta j 0*m 0)*Real.exp (-m 0*y)),
      v 1 - (-(delta j 1*m 1)*Real.exp (-m 1*y))] := by
  ext k
  fin_cases k <;> fin_cases j <;> simp [delta] <;> ring

private theorem derivative_error_eq (m : Fin 2 → ℝ) (j : Fin 2)
    (v K : Fin 2 → ℝ) (y : ℝ) :
    (![v 0,v 1,K 0,K 1] : E) + (m j * Real.exp (-m j*y)) •
      ![delta j 0,delta j 1,-m 0 * delta j 0,-m 1 * delta j 1] =
    ![v 0 - (-(delta j 0*m 0)*Real.exp (-m 0*y)),
      v 1 - (-(delta j 1*m 1)*Real.exp (-m 1*y)),
      K 0 - delta j 0*m 0^2*Real.exp (-m 0*y),
      K 1 - delta j 1*m 1^2*Real.exp (-m 1*y)] := by
  ext k
  fin_cases k <;> fin_cases j <;> simp [delta] <;> ring

private theorem whole_error_bound (β : P) (j : Fin 2)
    (x v K : Fin 2 → ℝ) (y B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hx : ∀ i : Fin 2, |x i - delta j i * Real.exp (-mass β i*y)| ≤ B*e)
    (hv : ∀ i : Fin 2,
      |v i - (-(delta j i*mass β i)*Real.exp (-mass β i*y))| ≤ B*e)
    (hK : ∀ i : Fin 2,
      |K i - delta j i*mass β i^2*Real.exp (-mass β i*y)| ≤ B*e) :
    ‖(![x 0,x 1,v 0,v 1] : E) - Real.exp (-mass β j*y) • leadingState β j‖ +
      ‖(![v 0,v 1,K 0,K 1] : E) +
        (mass β j*Real.exp (-mass β j*y)) • leadingState β j‖ ≤ 2*B*e := by
  have hBe : 0 ≤ B*e := mul_nonneg hB he
  have hs : ‖(![x 0,x 1,v 0,v 1] : E) -
      Real.exp (-mass β j*y) • leadingState β j‖ ≤ B*e := by
    change ‖(![x 0,x 1,v 0,v 1] : E) - Real.exp (-mass β j*y) •
      ![delta j 0,delta j 1,-mass β 0*delta j 0,-mass β 1*delta j 1]‖ ≤ B*e
    rw [state_error_eq]
    apply (pi_norm_le_iff_of_nonneg hBe).mpr
    intro k
    fin_cases k
    · change ‖x 0-delta j 0*Real.exp (-mass β 0*y)‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hx 0
    · change ‖x 1-delta j 1*Real.exp (-mass β 1*y)‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hx 1
    · change ‖v 0-(-(delta j 0*mass β 0)*Real.exp (-mass β 0*y))‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hv 0
    · change ‖v 1-(-(delta j 1*mass β 1)*Real.exp (-mass β 1*y))‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hv 1
  have hd : ‖(![v 0,v 1,K 0,K 1] : E) +
      (mass β j*Real.exp (-mass β j*y)) • leadingState β j‖ ≤ B*e := by
    change ‖(![v 0,v 1,K 0,K 1] : E) + (mass β j*Real.exp (-mass β j*y)) •
      ![delta j 0,delta j 1,-mass β 0*delta j 0,-mass β 1*delta j 1]‖ ≤ B*e
    rw [derivative_error_eq]
    apply (pi_norm_le_iff_of_nonneg hBe).mpr
    intro k
    fin_cases k
    · change ‖v 0-(-(delta j 0*mass β 0)*Real.exp (-mass β 0*y))‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hv 0
    · change ‖v 1-(-(delta j 1*mass β 1)*Real.exp (-mass β 1*y))‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hv 1
    · change ‖K 0-delta j 0*mass β 0^2*Real.exp (-mass β 0*y)‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hK 0
    · change ‖K 1-delta j 1*mass β 1^2*Real.exp (-mass β 1*y)‖ ≤ B*e
      simpa only [Real.norm_eq_abs] using hK 1
  linarith only [hs, hd]

private theorem value_limit_of_normalization (f : ℝ → ℝ) (m a : ℝ)
    (hm : 0 < m) (h : Tendsto (fun y => Real.exp (m*y)*f y) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 0) := by
  have he : Tendsto (fun y : ℝ => Real.exp (-m*y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hm))
  have hid : (fun y : ℝ => Real.exp (-m*y)*(Real.exp (m*y)*f y)) = f := by
    funext y
    rw [← mul_assoc, ← Real.exp_add, show -m*y+m*y = 0 by ring, Real.exp_zero, one_mul]
  simpa only [hid, zero_mul] using he.mul h

/-- One actual global family, fixed before all later Cauchy times. Every
source estimate, common cutoff, fixed point and global extension is produced
inside the proof. Raw spanning and finrank are deliberately separate. -/
theorem exists_global_normalized_modes (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ YJ c C : ℝ, 1 ≤ YJ ∧ 0 < c ∧ 0 < C ∧ ∀ S : ℝ, YJ ≤ S →
      ∃ U : (j : Fin 2) → (β : J) →
        {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution (β : P) V},
        (∀ Y : ℝ, S ≤ Y → ∀ j : Fin 2,
          Continuous (fun β : J => cauchyState (β : P) (U j β) Y)) ∧
        (∀ (β : J) (j : Fin 2) (y : ℝ), S ≤ y →
          ‖cauchyState (β : P) (U j β) y -
              Real.exp (-mass (β : P) j*y) • leadingState (β : P) j‖ +
            ‖deriv (cauchyState (β : P) (U j β)) y +
              (mass (β : P) j*Real.exp (-mass (β : P) j*y)) • leadingState (β : P) j‖ ≤
                C*Real.exp (-(mass (β : P) j+c)*y)) ∧
        (∀ (β : J) (j i : Fin 2),
          Tendsto (fun y => Real.exp (mass (β : P) i*y) *
            (![ (U j β).val.1 y,(U j β).val.2 y] : Fin 2 → ℝ) i)
            atTop (𝓝 (if i=j then (1 : ℝ) else 0))) ∧
        (∀ (β : J) (j : Fin 2), Tendsto (U j β).val.1 atTop (𝓝 0) ∧
          Tendsto (U j β).val.2 atTop (𝓝 0)) ∧
        (∀ (β : J) (Y : ℝ), S ≤ Y →
          LinearIndependent ℝ (fun j : Fin 2 => cauchyState (β : P) (U j β) Y)) ∧
        (∀ (β : J) (j : Fin 2) (Y : ℝ),
          cauchyState (β : P) (U j β) Y ∈ interfaceRightData (β : P) Y) := by
  classical
  obtain ⟨mStar, σ, M, Y0, YJ, hmStar, hσ, hM, hY0, hY0J,
    d, hfields, hden, _hbound, hhalf, hmcont, hrcont, hQcont, _⟩ :=
      InterfaceJostData.exists_uniform_source_data J hJ
  let Dstar : ℝ := σ*(2*mStar+σ)
  let Pmax : ℝ := 2*Real.sqrt 2+σ
  let B : ℝ := (2*M/Dstar)*(1+Pmax)^2
  have hDstar : 0 < Dstar := by dsimp only [Dstar]; positivity
  have hPmax : 0 < Pmax := by dsimp only [Pmax]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨YJ, σ, 2*B, hY0.trans hY0J, hσ, by positivity, ?_⟩
  intro S hS
  let S0 : Ici Y0 := ⟨S, hY0J.trans hS⟩
  let ds : J → Fin 2 → CoupledJostOperator.Data S := fun β j => d S0 β j
  have hds (β : J) (j : Fin 2) := hfields S0 β j
  have hL (β : J) (j : Fin 2) : ‖CoupledJostOperator.operator (ds β j)‖ ≤ (1/2 : ℝ) :=
    (hhalf S0 hS β j).2
  have hmatchRate (β : J) (j : Fin 2) : (ds β j).r j = (ds β j).m j := by
    rw [(hds β j).2.1, (hds β j).1]
    exact InterfaceJostData.modeWeight_self (β : P) j
  have hFamily (j : Fin 2) :
      ∃ F : J → (Ici S →ᵇ (Fin 2 → ℝ)),
        (∀ β : J, F β = CoupledJostModeFixedPoint.homogeneous S j +
          CoupledJostOperator.operator (ds β j) (F β)) ∧
        (∀ (β : J) (G : Ici S →ᵇ (Fin 2 → ℝ)),
          G = CoupledJostModeFixedPoint.homogeneous S j + CoupledJostOperator.operator (ds β j) G →
            G = F β) ∧
        (∀ β : J, ‖F β‖ ≤ 2) ∧ Continuous F ∧
          CoupledJostModeJetContinuity.JointRayJets (fun β => ds β j) j F := by
    exact CoupledJostModeJetContinuity.exists_joint_ray_jets_family (fun β => ds β j) j
      (fun β => hL β j) hσ hM.le hmStar
      (fun β => (hds β j).2.2.1) (fun β => (hds β j).2.2.2.1)
      (fun β i => (hden S0 β j i).1)
      (fun i => hmcont S0 j i) (fun i => hrcont S0 j i)
      (fun i k => hQcont S0 j i k) (fun β => hmatchRate β j)
  choose F _hFix _hUnique _hNorm _hFC0 hJets using hFamily
  let f := fun j β i => CoupledTailForcing.forcingAux S (ds β j).r (ds β j).Q (F j β) i
  let R := fun j β i x => ∫ s : ℝ in Ici x,
    Real.sinh ((ds β j).m i*(s-x))/(ds β j).m i*f j β i s
  let V := fun j β i x => -(∫ s : ℝ in Ici x,
    Real.cosh ((ds β j).m i*(s-x))*f j β i s)
  let u := fun j β i x => delta j i*Real.exp (-(ds β j).m i*x)+R j β i x
  let v := fun j β i x => -(delta j i*(ds β j).m i)*Real.exp (-(ds β j).m i*x)+V j β i x
  let K := fun j β i x => (ds β j).m i^2*u j β i x+
    ∑ k : Fin 2, (ds β j).Q i k (projIci S x)*u j β k x
  have hRec (j : Fin 2) (β : J) :
      CoupledJostModeState.ClosedRayReconstruction (ds β j) j (F j β) :=
    (hJets j).1 β
  have hExt (j : Fin 2) (β : J) :
      ∃ U : {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution (β : P) V},
        (∀ y : ℝ, S ≤ y →
          cauchyState (β : P) U y = (![u j β 0 y,u j β 1 y,v j β 0 y,v j β 1 y] : E) ∧
          deriv (cauchyState (β : P) U) y = (![v j β 0 y,v j β 1 y,K j β 0 y,K j β 1 y] : E)) ∧
        (∀ W : {V : (ℝ → ℝ) × (ℝ → ℝ) // InterfaceJacobiSolution (β : P) V},
          (∀ y : ℝ, S ≤ y → cauchyState (β : P) W y =
            (![u j β 0 y,u j β 1 y,v j β 0 y,v j β 1 y] : E)) → W=U) := by
    exact exists_global_extension_of_reconstruction (β : P) (ds β j) j (F j β)
      (hds β j).1 (hds β j).2.2.2.2 (hRec j β)
  choose U hU _hExtUnique using hExt
  let p := fun j β i => (ds β j).r i+σ
  let D := fun j β i => (p j β i)^2-(ds β j).m i^2
  have hp0 (j : Fin 2) (β : J) (i : Fin 2) : 0 ≤ p j β i := by
    have hm := (ds β j).rate_pos i
    have hr := (ds β j).weight_ge i
    dsimp only [p]
    linarith only [hm, hr, hσ]
  have hpUpper (j : Fin 2) (β : J) (i : Fin 2) : p j β i ≤ Pmax := by
    have hr := InterfaceJostData.modeWeight_le_twice_sqrt_two (β : P) j i
    rw [← (hds β j).2.1] at hr
    dsimp only [p, Pmax]
    linarith only [hr]
  have hD (j : Fin 2) (β : J) (i : Fin 2) : Dstar ≤ D j β i := (hden S0 β j i).2
  have hjet (j : Fin 2) (β : J) (i : Fin 2) (y : ℝ) (hy : S ≤ y) :
      (|u j β i y-delta j i*Real.exp (-mass (β : P) i*y)| ≤ B*Real.exp (-p j β i*y)) ∧
      (|v j β i y-(-(delta j i*mass (β : P) i)*Real.exp (-mass (β : P) i*y))| ≤
        B*Real.exp (-p j β i*y)) ∧
      (|K j β i y-delta j i*mass (β : P) i^2*Real.exp (-mass (β : P) i*y)| ≤
        B*Real.exp (-p j β i*y)) := by
    have hr := hRec j β
    dsimp only [CoupledJostModeState.ClosedRayReconstruction] at hr
    have htail := (hr i).2.2.2.2.2 y hy
    have hpos := htail.2.2.2.2.1
    have hvel := htail.2.2.2.2.2.1
    have hcurv := htail.2.2.2.2.2.2
    change |u j β i y-delta j i*Real.exp (-(ds β j).m i*y)| ≤
      (2*(ds β j).M)*Real.exp (-((ds β j).r i+(ds β j).σ)*y)/
        (((ds β j).r i+(ds β j).σ)^2-(ds β j).m i^2) at hpos
    change |v j β i y-(-(delta j i*(ds β j).m i)*Real.exp (-(ds β j).m i*y))| ≤
      (2*(ds β j).M)*((ds β j).r i+(ds β j).σ)*
        Real.exp (-((ds β j).r i+(ds β j).σ)*y)/
        (((ds β j).r i+(ds β j).σ)^2-(ds β j).m i^2) at hvel
    change |K j β i y-delta j i*(ds β j).m i^2*Real.exp (-(ds β j).m i*y)| ≤
      (2*(ds β j).M)*((ds β j).r i+(ds β j).σ)^2*
        Real.exp (-((ds β j).r i+(ds β j).σ)*y)/
        (((ds β j).r i+(ds β j).σ)^2-(ds β j).m i^2) at hcurv
    rw [(hds β j).2.2.1, (hds β j).2.2.2.1] at hpos hvel hcurv
    have hc := three_coefficient_bounds hM hDstar (hD j β i)
      (hp0 j β i) (hpUpper j β i) hPmax.le
    have hm := congrFun (hds β j).1 i
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ = |u j β i y-delta j i*Real.exp (-(ds β j).m i*y)| := by rw [hm]
        _ ≤ (2*M)*Real.exp (-p j β i*y)/D j β i := hpos
        _ = (2*M/D j β i)*Real.exp (-p j β i*y) := by ring
        _ ≤ B*Real.exp (-p j β i*y) :=
          mul_le_mul_of_nonneg_right hc.1 (Real.exp_pos _).le
    · calc
        _ = |v j β i y-(-(delta j i*(ds β j).m i)*Real.exp (-(ds β j).m i*y))| := by rw [hm]
        _ ≤ (2*M)*p j β i*Real.exp (-p j β i*y)/D j β i := hvel
        _ = (2*M*p j β i/D j β i)*Real.exp (-p j β i*y) := by ring
        _ ≤ B*Real.exp (-p j β i*y) :=
          mul_le_mul_of_nonneg_right hc.2.1 (Real.exp_pos _).le
    · calc
        _ = |K j β i y-delta j i*(ds β j).m i^2*Real.exp (-(ds β j).m i*y)| := by rw [hm]
        _ ≤ (2*M)*(p j β i)^2*Real.exp (-p j β i*y)/D j β i := hcurv
        _ = (2*M*(p j β i)^2/D j β i)*Real.exp (-p j β i*y) := by ring
        _ ≤ B*Real.exp (-p j β i*y) :=
          mul_le_mul_of_nonneg_right hc.2.2 (Real.exp_pos _).le
  have hPosMatch (j : Fin 2) (β : J) (i : Fin 2) (y : ℝ) (hy : S ≤ y) :
      (![ (U j β).val.1 y,(U j β).val.2 y] : Fin 2 → ℝ) i = u j β i y := by
    have h := (hU j β y hy).1
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  have hOwn (β : J) (j i : Fin 2) :
      Tendsto (fun y => Real.exp (mass (β : P) i*y) *
        (![ (U j β).val.1 y,(U j β).val.2 y] : Fin 2 → ℝ) i)
        atTop (𝓝 (if i=j then (1 : ℝ) else 0)) := by
    have hgap : mass (β : P) i < p j β i := by
      have hr := (ds β j).weight_ge i
      rw [(hds β j).1] at hr
      dsimp only [p]
      linarith only [hr, hσ]
    apply normalized_limit_of_bound
      (fun y => (![ (U j β).val.1 y,(U j β).val.2 y] : Fin 2 → ℝ) i)
      (delta j i) (mass (β : P) i) (p j β i) B S hgap
    intro y hy
    rw [hPosMatch j β i y hy]
    exact (hjet j β i y hy).1
  have hValue (β : J) (j : Fin 2) :
      Tendsto (U j β).val.1 atTop (𝓝 0) ∧ Tendsto (U j β).val.2 atTop (𝓝 0) :=
    ⟨value_limit_of_normalization (U j β).val.1 (mass (β : P) 0) (delta j 0)
        (mass_pos (β : P) 0) (hOwn β j 0),
      value_limit_of_normalization (U j β).val.2 (mass (β : P) 1) (delta j 1)
        (mass_pos (β : P) 1) (hOwn β j 1)⟩
  refine ⟨U, ?_, ?_, hOwn, hValue, ?_, ?_⟩
  · intro Y hY j
    have hc (i : Fin 2) : Continuous (fun β : J => u j β i Y) := by
      exact Continuous.comp
        (g := fun z : J × Ici S => u j z.1 i (z.2 : ℝ))
        (f := fun β : J => (β, (⟨Y,hY⟩ : Ici S)))
        ((hJets j).2 i).1 (continuous_id.prodMk continuous_const)
    have hv (i : Fin 2) : Continuous (fun β : J => v j β i Y) := by
      exact Continuous.comp
        (g := fun z : J × Ici S => v j z.1 i (z.2 : ℝ))
        (f := fun β : J => (β, (⟨Y,hY⟩ : Ici S)))
        ((hJets j).2 i).2.1 (continuous_id.prodMk continuous_const)
    have hvec : Continuous (fun β : J => (![u j β 0 Y,u j β 1 Y,v j β 0 Y,v j β 1 Y] : E)) := by
      apply continuous_pi
      intro k
      fin_cases k
      · exact hc 0
      · exact hc 1
      · exact hv 0
      · exact hv 1
    exact hvec.congr (fun β => (hU j β Y hY).1.symm)
  · intro β j y hy
    have hy0 : 0 ≤ y := zero_le_one.trans (hY0.trans (hY0J.trans (hS.trans hy)))
    have hw (i : Fin 2) : B*Real.exp (-p j β i*y) ≤
        B*Real.exp (-(mass (β : P) j+σ)*y) := by
      have hr := (InterfaceJostData.modeWeight_ge (β : P) j i).2
      rw [← (hds β j).2.1] at hr
      have hp : mass (β : P) j+σ ≤ p j β i := by dsimp only [p]; linarith only [hr]
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply Real.exp_le_exp.mpr
      nlinarith only [hp, hy0]
    rw [(hU j β y hy).1, (hU j β y hy).2]
    exact whole_error_bound (β : P) j (fun i => u j β i y)
      (fun i => v j β i y) (fun i => K j β i y) y B
      (Real.exp (-(mass (β : P) j+σ)*y)) hB.le (Real.exp_pos _).le
      (fun i => (hjet j β i y hy).1.trans (hw i))
      (fun i => (hjet j β i y hy).2.1.trans (hw i))
      (fun i => (hjet j β i y hy).2.2.trans (hw i))
  · intro β Y _hY
    exact linearIndependent_of_channel_limits (β : P) (fun j => U j β) (hOwn β) Y
  · intro β j Y
    exact ⟨(U j β).val, (U j β).property, (hValue β j).1, (hValue β j).2, rfl⟩

end GiantVortex.InterfaceGlobalNormalizedModes

end
