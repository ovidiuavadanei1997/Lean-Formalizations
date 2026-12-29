module

public import GiantVortex.Frozen.InterfaceOrbitCharacterizationV1
public import GiantVortex.HalfLineAffineTraceContinuity
public import GiantVortex.HalfLineGaussianPointwiseSum
public import GiantVortex.HalfLineGaussianRateInclusion
public import GiantVortex.HalfLineAffineTraceDerivative
public import GiantVortex.HalfLineNonlinearBoundaryCharacterization

/-! Literal half-line charts give the full boundary class and its physical
parameter and trace regularity, at the original strong-ball rate. -/

noncomputable section
public section
open Set Filter MeasureTheory
open scoped Topology
namespace GiantVortex.NonlinearLeft
open ScalarReductionOfOrder

set_option backward.isDefEq.respectTransparency false in
theorem halfLine_boundary_chart_properties {J : Set (Ioo (0:ℝ) 4)} {K c p B ε : ℝ}
    (hK1 : 1 ≤ K) (hc : 0 < c) (hp : 0 ≤ p) (hcut : p ≤ c/2*K^2)
    (hB : 0 < B) (hε : 0 ≤ ε) :
    let ha : -1 < K := by linarith only [hK1]
    let w := HalfLineGaussian.weight ha c p
    let dw := HalfLineGaussian.derivativeWeight ha c p
    let E := HalfLineC1.Jet K w dw
    let State := WithLp 1 (E × E)
    let r := ε*(1+K)^(-p)
    let Cder := (3/2:ℝ)*(1+B)
    let I := fun β : Ioo (0:ℝ) 4 =>
      {C : ℝ | |C-(interfaceOrbit β).1 (-K)| ≤ (interfaceOrbit β).1 (-K)/2}
    ∀ Z dZ : J → ℝ → State,
    ((∀ β : J,
      ∃ dm dmp : ℝ → ℝ,
        dm K = 1 ∧ Tendsto dm atTop (𝓝 0) ∧
        (∀ x ∈ Ici K, 0 < dm x ∧ HasDerivAt dm (dmp x) x ∧
          HasDerivAt dmp (((β.val : ℝ)*x^2-(β.val:ℝ))*dm x) x) ∧
        (∀ x ∈ Ici K, |dmp x| ≤ B * (1 + x) * dm x) ∧
        (∀ x ∈ Ici K, ∀ s ∈ Ici x,
          dm s / dm x ≤ Real.exp (-(4*c)*(s^2-x^2))) ∧
        (let G : C(Ici K,ℝ) := ⟨fun x => Real.sqrt (β.val:ℝ)*(x:ℝ),
           continuous_const.mul continuous_subtype_val⟩
         let Eqn := fun C (z : State) => ∀ x,
           HalfLineC1.value z.fst x = C*dm x +
             ScalarHalfLine.response dm (companion dm K)
               (HalfLineC1.extend (NonlinearLeft.scalarSourceMap (β.val:ℝ) G
                 (HalfLineC1.value z.fst) (HalfLineC1.value z.snd))) K x ∧
           HalfLineC1.value z.snd x = ∫ t in Ici (x:ℝ), (t-x)*
             HalfLineC1.extend (NonlinearLeft.magneticSourceMap G
               (HalfLineC1.value z.fst) (HalfLineC1.value z.snd)) t
         ContDiffOn ℝ 1 (Z β) (I β.val) ∧ ContinuousOn (dZ β) (I β.val) ∧
           (∀ C ∈ I β.val, HasDerivWithinAt (Z β) (dZ β C) (I β.val) C ∧
             ‖dZ β C‖ ≤ (3/2:ℝ)*(1+B)*(1+K)^(-p)) ∧
           ∀ C ∈ I β.val, ‖Z β C‖ ≤ r/2 ∧ Eqn C (Z β C) ∧
             ∀ z : State, ‖z‖ ≤ r → Eqn C z → z = Z β C)) ∧
        ContinuousOn (fun t : J × ℝ => HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (Z t.1 t.2))
          {t | t.2 ∈ I t.1.val} ∧
        ContinuousOn (fun t : J × ℝ => HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (dZ t.1 t.2))
          {t | t.2 ∈ I t.1.val}) →
    (∀ β : J,
        let Sol := fun C (z : State) =>
          ‖z‖ ≤ r ∧ HalfLineC1.value z.fst ⟨K,le_rfl⟩ = C ∧
          (∃ v q : ℝ → ℝ,
            (∀ x : Ici K, v x = HalfLineC1.velocity z.fst x ∧
              q x = Real.sqrt (β.val:ℝ)+HalfLineC1.velocity z.snd x) ∧
            ∀ x : Ici K,
              HasDerivWithinAt v (((Real.sqrt (β.val:ℝ)*(x:ℝ)+HalfLineC1.value z.snd x)^2-(β.val:ℝ))*
                HalfLineC1.value z.fst x+(β.val:ℝ)*(HalfLineC1.value z.fst x)^3) (Ici K) (x:ℝ) ∧
              HasDerivWithinAt q (2*(Real.sqrt (β.val:ℝ)*(x:ℝ)+HalfLineC1.value z.snd x)*
                (HalfLineC1.value z.fst x)^2) (Ici K) (x:ℝ)) ∧
          Tendsto (HalfLineC1.value z.fst) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.value z.snd) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0) ∧
          Tendsto (HalfLineC1.velocity z.snd) (comap (fun x : Ici K => (x:ℝ)) atTop) (𝓝 0)
        ContDiffOn ℝ 1 (Z β) (I β.val) ∧ ContinuousOn (dZ β) (I β.val) ∧ ∀ C ∈ I β.val,
          0 < C ∧ HasDerivWithinAt (Z β) (dZ β C) (I β.val) C ∧
          HasDerivWithinAt (fun t =>
            ![HalfLineC1.value (Z β t).fst ⟨K,le_rfl⟩,
              Real.sqrt (β.val:ℝ)*K+HalfLineC1.value (Z β t).snd ⟨K,le_rfl⟩,
              -HalfLineC1.velocity (Z β t).fst ⟨K,le_rfl⟩,
              -(Real.sqrt (β.val:ℝ)+HalfLineC1.velocity (Z β t).snd ⟨K,le_rfl⟩)])
            (HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (dZ β C)) (I β.val) C ∧
          ‖dZ β C‖ ≤ Cder*(1+K)^(-p) ∧
          (∀ x : Ici K,
            |HalfLineC1.value (dZ β C).fst x|+|HalfLineC1.value (dZ β C).snd x|+
              (1+(x:ℝ))⁻¹*(|HalfLineC1.velocity (dZ β C).fst x|+|HalfLineC1.velocity (dZ β C).snd x|) ≤
              (Cder*(1+K)^(-p))*HalfLineGaussian.weight ha (c/2) p x) ∧
          ‖Z β C‖ ≤ r/2 ∧ Sol C (Z β C) ∧ ∀ z : State, Sol C z → z = Z β C) ∧
        ContinuousOn (fun t : J × ℝ =>
          ![HalfLineC1.value (Z t.1 t.2).fst ⟨K,le_rfl⟩,
            Real.sqrt (t.1.val:ℝ)*K+HalfLineC1.value (Z t.1 t.2).snd ⟨K,le_rfl⟩,
            -HalfLineC1.velocity (Z t.1 t.2).fst ⟨K,le_rfl⟩,
            -(Real.sqrt (t.1.val:ℝ)+HalfLineC1.velocity (Z t.1 t.2).snd ⟨K,le_rfl⟩)])
          {t | t.2 ∈ I t.1.val} ∧
        ContinuousOn (fun t : J × ℝ => HalfLineC1.leftTraceCLM ⟨K,le_rfl⟩ (dZ t.1 t.2))
          {t | t.2 ∈ I t.1.val} := by
  intro ha w dw E State r Cder I Z dZ hdata
  obtain ⟨hlim,hZjoint,hDjoint⟩ := hdata
  have hr : 0 ≤ r := mul_nonneg hε (Real.rpow_nonneg (by linarith only [hK1]) _)
  refine ⟨?_,?_,hDjoint⟩
  · intro β Sol
    obtain ⟨dm,dmp,hdmK,hdmlim,hmodel,hjet,hratio,hZs,hdZc,hdZ,hZ⟩ := hlim β
    have hratio2 : ∀ x ∈ Ici K, ∀ t ∈ Ici x,
        dm t/dm x ≤ Real.exp (-(2*c)*(t^2-x^2)) := fun x hx t ht =>
      (hratio x hx t ht).trans (ScalarMixedGaussianWeightedBound.exp_rate_mono
        (by linarith only [hc] : 2*c ≤ 4*c) ((zero_le_one.trans hK1).trans hx) ht)
    refine ⟨hZs,hdZc,?_⟩
    intro C hC
    have hph := ((interfaceOrbit_characterization β.val).2.1 (-K)).1
    have hCpos : 0 < C := by
      have habs : |C-(interfaceOrbit β.val).1 (-K)| ≤ (interfaceOrbit β.val).1 (-K)/2 := hC
      have hh := (abs_le.mp habs).1
      linarith only [hh,hph]
    have htrace := HalfLineC1.hasDerivWithinAt_affine_leftTrace ⟨K,le_rfl⟩
      (Real.sqrt (β.val:ℝ)*K) (Real.sqrt (β.val:ℝ)) (hdZ C hC).1
    rw [← HalfLineC1.leftTraceCLM_apply] at htrace
    refine ⟨hCpos,(hdZ C hC).1,htrace,(hdZ C hC).2,?_,?_⟩
    · intro x
      exact (HalfLineGaussian.pointwise_sum_le ha (dZ β C) x).trans
        (mul_le_mul (hdZ C hC).2
          (HalfLineGaussian.weight_mono_rate (zero_le_one.trans hK1)
            (by linarith only [hc] : c/2 ≤ c) x)
          (HalfLineGaussian.weight_pos ha c p x).le (by positivity))
    · have hiff := fun φ g => halfLine_integral_iff_nonlinear_boundary (C := C)
        hK1 hc hp hcut hB.le β.val.property.1 β.val.property.2.le
        (fun x hx => (hmodel x hx).2.1.hasDerivWithinAt)
        (fun x hx => (hmodel x hx).2.2.hasDerivWithinAt)
        hdmK (fun x hx => (hmodel x hx).1) hdmlim hratio2 hjet φ g
      exact ⟨(hZ C hC).1,⟨(hZ C hC).1.trans (half_le_self hr),
        (hiff (Z β C).fst (Z β C).snd).mp (hZ C hC).2.1⟩,
        fun z hz => (hZ C hC).2.2 z hz.1 ((hiff z.fst z.snd).mpr hz.2)⟩
  · have hsqrt : Continuous (fun t : J × ℝ => Real.sqrt (t.1.val:ℝ)) :=
      Real.continuous_sqrt.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
    exact HalfLineC1.continuousOn_affine_leftTrace
      (w := w) (dw := dw) (s := {t : J × ℝ | t.2 ∈ I t.1.val})
      (fun t : J × ℝ => Z t.1 t.2) ⟨K,le_rfl⟩
      (fun t => Real.sqrt (t.1.val:ℝ)*K) (fun t => Real.sqrt (t.1.val:ℝ))
      (hsqrt.mul_const K).continuousOn hsqrt.continuousOn hZjoint

end GiantVortex.NonlinearLeft
end
