module

public import GiantVortex.ContinuousIntervalMixedResponse
public import GiantVortex.ScalarMixedKernelIntegral
public import GiantVortex.ScalarMixedInteriorUniqueness

/-! Literal finite scalar inverses on the intrinsic interval jet carrier. -/

noncomputable section
public section
open Set MeasureTheory
namespace GiantVortex.ContinuousIntervalMixedInverse
open IntervalC1 ScalarMixedGreenCalculus

/-- Arbitrary intrinsic jets satisfy mixed uniqueness from interior second jets alone. -/
theorem intrinsic_mixed_unique {K T : ℝ} (hKT : K < T) {V d dp F : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (hd : ∀ y ∈ Ioo K T, HasDerivAt d (dp y) y)
    (hdp : ∀ y ∈ Ioo K T, HasDerivAt dp (V y * d y) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (u v : Jet K T)
    (hup : ∀ y ∈ Ioo K T, HasDerivAt (IccExtend hKT.le (velocity u))
      (V y * IccExtend hKT.le (value u) y + F y) y)
    (hvp : ∀ y ∈ Ioo K T, HasDerivAt (IccExtend hKT.le (velocity v))
      (V y * IccExtend hKT.le (value v) y + F y) y)
    (hK : value u ⟨K, le_rfl, hKT.le⟩ = value v ⟨K, le_rfl, hKT.le⟩)
    (hT : value u ⟨T, hKT.le, le_rfl⟩ * dp T - velocity u ⟨T, hKT.le, le_rfl⟩ * d T =
      value v ⟨T, hKT.le, le_rfl⟩ * dp T - velocity v ⟨T, hKT.le, le_rfl⟩ * d T) : u = v := by
  apply ext_value hKT
  have heq := ScalarMixedInteriorUniqueness.mixed_solution_unique hKT hdc hdpc
    (value u).continuous.Icc_extend'.continuousOn (velocity u).continuous.Icc_extend'.continuousOn
    (value v).continuous.Icc_extend'.continuousOn (velocity v).continuous.Icc_extend'.continuousOn hd hdp
    (fun y hy => (hasDerivWithinAt_clamped_jet hKT.le u (Ioo_subset_Icc_self hy)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)) hup
    (fun y hy => (hasDerivWithinAt_clamped_jet hKT.le v (Ioo_subset_Icc_self hy)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)) hvp hne
    (by simpa only [IccExtend_of_mem hKT.le (value u) ⟨le_rfl, hKT.le⟩,
      IccExtend_of_mem hKT.le (value v) ⟨le_rfl, hKT.le⟩] using hK)
    (by simpa only [IccExtend_of_mem hKT.le (value u) ⟨hKT.le, le_rfl⟩,
      IccExtend_of_mem hKT.le (value v) ⟨hKT.le, le_rfl⟩,
      IccExtend_of_mem hKT.le (velocity u) ⟨hKT.le, le_rfl⟩,
      IccExtend_of_mem hKT.le (velocity v) ⟨hKT.le, le_rfl⟩] using hT)
  exact fun x => (IccExtend_of_mem hKT.le (value u) x.property).symm.trans
    ((heq x x.property).1.trans (IccExtend_of_mem hKT.le (value v) x.property))

/-- A continuous intrinsic velocity may be differentiated through any agreeing interior representative. -/
theorem hasDerivAt_velocity_of_rep {K T : ℝ} (hKT : K < T) (z : Jet K T)
    {g Q : ℝ → ℝ} (hg : ∀ x : Icc K T, g x = velocity z x)
    (hd : ∀ x ∈ Ioo K T, HasDerivAt g (Q x) x) :
    ∀ x ∈ Ioo K T, HasDerivAt (IccExtend hKT.le (velocity z)) (Q x) x :=
  fun x hx => ((hd x hx).hasDerivWithinAt.congr_of_mem
    (fun y hy => (IccExtend_of_mem hKT.le (velocity z) hy).trans (hg ⟨y, hy⟩).symm)
    (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- The analogous representative transfer retains the exact endpoint within derivatives. -/
theorem hasDerivWithinAt_velocity_of_rep {K T : ℝ} (hKT : K ≤ T) (z : Jet K T)
    {g : ℝ → ℝ} {Q : Icc K T → ℝ} (hg : ∀ x : Icc K T, g x = velocity z x)
    (hd : ∀ x : Icc K T, HasDerivWithinAt g (Q x) (Icc K T) (x : ℝ)) :
    ∀ x : Icc K T, HasDerivWithinAt (IccExtend hKT (velocity z)) (Q x) (Icc K T) (x : ℝ) :=
  fun x => (hd x).congr_of_mem
    (fun y hy => (IccExtend_of_mem hKT (velocity z) hy).trans (hg ⟨y, hy⟩).symm) x.property

/-- A literal ambient frame supplies a linear map, with no choice-defined inverse. -/
theorem exists_literalOperator {K T : ℝ} (hKT : K < T) {d dp ell ellp : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (hellc : ContinuousOn ell (Icc K T)) (hellpc : ContinuousOn ellp (Icc K T))
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hell : ∀ x ∈ Icc K T, HasDerivWithinAt ell (ellp x) (Icc K T) x) :
    ∃ S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T, ∀ F : C(Icc K T, ℝ),
      (∀ x : Icc K T, value (S F) x = response d ell (IccExtend hKT.le F) K T x) ∧
      (∀ x : Icc K T, velocity (S F) x = responseJet d dp ell ellp (IccExtend hKT.le F) K T x) := by
  let q : C(Icc K T, ℝ) → Jet K T := fun F =>
    ofFunctions (response d ell (IccExtend hKT.le F) K T)
      (responseJet d dp ell ellp (IccExtend hKT.le F) K T)
      (continuousOn_response hd hell F.continuous.Icc_extend'.continuousOn)
      (continuousOn_mixed_responseJet hdc hdpc hellc hellpc F.continuous.Icc_extend'.continuousOn)
      (fun x hx => hasDerivWithinAt_response hd hell F.continuous.Icc_extend'.continuousOn hx)
  have hadd : ∀ F G, q (F + G) = q F + q G := fun F G => ext_value hKT (fun x =>
    response_add
      (((hellc.mul F.continuous.Icc_extend'.continuousOn).mono
        (Icc_subset_Icc le_rfl x.property.2)).intervalIntegrable_of_Icc x.property.1)
      (((hellc.mul G.continuous.Icc_extend'.continuousOn).mono
        (Icc_subset_Icc le_rfl x.property.2)).intervalIntegrable_of_Icc x.property.1)
      (((hdc.mul F.continuous.Icc_extend'.continuousOn).mono
        (Icc_subset_Icc x.property.1 le_rfl)).intervalIntegrable_of_Icc x.property.2)
      (((hdc.mul G.continuous.Icc_extend'.continuousOn).mono
        (Icc_subset_Icc x.property.1 le_rfl)).intervalIntegrable_of_Icc x.property.2))
  have hsmul : ∀ (a : ℝ) F, q (a • F) = a • q F := fun a F =>
    ext_value hKT (fun x => response_const_mul d ell (IccExtend hKT.le F) K T x a)
  exact ⟨{ toFun := q, map_add' := hadd, map_smul' := hsmul }, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem response_congr_frame {K T x : ℝ} {d d' ell ell' F : ℝ → ℝ}
    (hx : x ∈ Icc K T) (hd : ∀ y ∈ Icc K T, d y = d' y)
    (hell : ∀ y ∈ Icc K T, ell y = ell' y) :
    response d ell F K T x = response d' ell' F K T x := by
  have hleft : (∫ s in K..x, ell s * F s) = ∫ s in K..x, ell' s * F s :=
    intervalIntegral.integral_congr (fun s hs => congrArg (fun a => a * F s)
      (hell s ⟨((uIcc_of_le hx.1) ▸ hs).1, ((uIcc_of_le hx.1) ▸ hs).2.trans hx.2⟩))
  have hright : (∫ s in x..T, d s * F s) = ∫ s in x..T, d' s * F s :=
    intervalIntegral.integral_congr (fun s hs => congrArg (fun a => a * F s)
      (hd s ⟨hx.1.trans (((uIcc_of_le hx.2) ▸ hs).1), ((uIcc_of_le hx.2) ▸ hs).2⟩))
  simp only [response, hd x hx, hell x hx, hleft, hright]

/-- The ambient literal construction is the existing operator used by the weighted estimates. -/
theorem eq_mixedIntegralOperator_of_values {K T : ℝ} (hKT : K < T) {d dp ell ellp : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (hellc : ContinuousOn ell (Icc K T)) (hellpc : ContinuousOn ellp (Icc K T))
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hell : ∀ x ∈ Icc K T, HasDerivWithinAt ell (ellp x) (Icc K T) x)
    (S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T)
    (hvalue : ∀ F (x : Icc K T), value (S F) x = response d ell (IccExtend hKT.le F) K T x) :
    S = mixedIntegralOperator hKT (ofFunctions d dp hdc hdpc hd)
      (ofFunctions ell ellp hellc hellpc hell) :=
  LinearMap.ext (fun F => ext_value hKT (fun x => (hvalue F x).trans
    (response_congr_frame x.property
      (fun _y hy => (IccExtend_of_mem hKT.le (value (ofFunctions d dp hdc hdpc hd)) hy).symm)
      (fun _y hy => (IccExtend_of_mem hKT.le (value (ofFunctions ell ellp hellc hellpc hell)) hy).symm))))

/-- The closed-interval representative form used by the public inverse clause implies uniqueness. -/
theorem intrinsic_mixed_unique_of_within_second {K T : ℝ} (hKT : K < T) {V d dp : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (hd : ∀ y ∈ Ioo K T, HasDerivAt d (dp y) y)
    (hdp : ∀ y ∈ Ioo K T, HasDerivAt dp (V y * d y) y)
    (hne : ∀ y ∈ Icc K T, d y ≠ 0) (F : C(Icc K T, ℝ)) (u v : Jet K T)
    (hu : ∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity u x) ∧
      ∀ x : Icc K T, HasDerivWithinAt g (V x * value u x + F x) (Icc K T) (x : ℝ))
    (hv : ∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity v x) ∧
      ∀ x : Icc K T, HasDerivWithinAt g (V x * value v x + F x) (Icc K T) (x : ℝ))
    (hK : value u ⟨K, le_rfl, hKT.le⟩ = value v ⟨K, le_rfl, hKT.le⟩)
    (hT : value u ⟨T, hKT.le, le_rfl⟩ * dp T - velocity u ⟨T, hKT.le, le_rfl⟩ * d T =
      value v ⟨T, hKT.le, le_rfl⟩ * dp T - velocity v ⟨T, hKT.le, le_rfl⟩ * d T) : u = v := by
  obtain ⟨gu, hgu, hgu'⟩ := hu
  obtain ⟨gv, hgv, hgv'⟩ := hv
  exact intrinsic_mixed_unique (F := IccExtend hKT.le F) hKT hdc hdpc hd hdp hne u v
    (fun y hy => ((hasDerivWithinAt_velocity_of_rep hKT.le u hgu hgu' ⟨y, Ioo_subset_Icc_self hy⟩).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).congr_deriv
        (by rw [IccExtend_of_mem hKT.le (value u) (Ioo_subset_Icc_self hy),
          IccExtend_of_mem hKT.le F (Ioo_subset_Icc_self hy)]))
    (fun y hy => ((hasDerivWithinAt_velocity_of_rep hKT.le v hgv hgv' ⟨y, Ioo_subset_Icc_self hy⟩).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).congr_deriv
        (by rw [IccExtend_of_mem hKT.le (value v) (Ioo_subset_Icc_self hy),
          IccExtend_of_mem hKT.le F (Ioo_subset_Icc_self hy)])) hK hT

/-- Full finite inverse from an explicit homogeneous frame, for every continuous forcing. -/
theorem exists_mixedInverse {K T : ℝ} (hKT : K < T) {V d dp ell ellp : ℝ → ℝ}
    (hdc : ContinuousOn d (Icc K T)) (hdpc : ContinuousOn dp (Icc K T))
    (hellc : ContinuousOn ell (Icc K T)) (hellpc : ContinuousOn ellp (Icc K T))
    (hd : ∀ x ∈ Icc K T, HasDerivWithinAt d (dp x) (Icc K T) x)
    (hdp : ∀ x ∈ Icc K T, HasDerivWithinAt dp (V x * d x) (Icc K T) x)
    (hell : ∀ x ∈ Icc K T, HasDerivWithinAt ell (ellp x) (Icc K T) x)
    (hellp : ∀ x ∈ Icc K T, HasDerivWithinAt ellp (V x * ell x) (Icc K T) x)
    (hne : ∀ x ∈ Icc K T, d x ≠ 0) (hellK : ell K = 0)
    (hW : ∀ x ∈ Icc K T, ell x * dp x - ellp x * d x = -1) :
    ∃ S : C(Icc K T, ℝ) →ₗ[ℝ] Jet K T,
      S = mixedIntegralOperator hKT (ofFunctions d dp hdc hdpc hd)
        (ofFunctions ell ellp hellc hellpc hell) ∧
      ∀ F : C(Icc K T, ℝ),
        (∀ x : Icc K T, value (S F) x = response d ell (IccExtend hKT.le F) K T x) ∧
        (∀ x : Icc K T, velocity (S F) x = responseJet d dp ell ellp (IccExtend hKT.le F) K T x) ∧
        (∀ x : Icc K T, value (S F) x = ∫ s in K..T,
          (if (x : ℝ) ≤ s then -ell x * d s else -d x * ell s) * IccExtend hKT.le F s) ∧
        (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity (S F) x) ∧
          ∀ x : Icc K T, HasDerivWithinAt g (V x * value (S F) x + F x) (Icc K T) (x : ℝ)) ∧
        value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 ∧
        (value (S F) ⟨T, hKT.le, le_rfl⟩ * dp T - velocity (S F) ⟨T, hKT.le, le_rfl⟩ * d T = 0) ∧
        (∀ z : Jet K T,
          (∀ y ∈ Ioo K T, HasDerivAt (IccExtend hKT.le (velocity z))
            (V y * IccExtend hKT.le (value z) y + IccExtend hKT.le F y) y) →
          value z ⟨K, le_rfl, hKT.le⟩ = 0 →
          (value z ⟨T, hKT.le, le_rfl⟩ * dp T - velocity z ⟨T, hKT.le, le_rfl⟩ * d T = 0) → z = S F) ∧
        (∀ z : Jet K T,
          (∃ g : ℝ → ℝ, (∀ x : Icc K T, g x = velocity z x) ∧
            ∀ x : Icc K T, HasDerivWithinAt g (V x * value z x + F x) (Icc K T) (x : ℝ)) →
          value z ⟨K, le_rfl, hKT.le⟩ = 0 →
          (value z ⟨T, hKT.le, le_rfl⟩ * dp T - velocity z ⟨T, hKT.le, le_rfl⟩ * d T = 0) → z = S F) := by
  obtain ⟨S, hS⟩ := exists_literalOperator hKT hdc hdpc hellc hellpc hd hell
  refine ⟨S, eq_mixedIntegralOperator_of_values hKT hdc hdpc hellc hellpc hd hell S (fun F => (hS F).1), ?_⟩
  intro F
  have hsecond : ∀ x : Icc K T,
      HasDerivWithinAt (responseJet d dp ell ellp (IccExtend hKT.le F) K T)
        (V x * value (S F) x + F x) (Icc K T) (x : ℝ) := fun x =>
    (hasDerivWithinAt_responseJet hd hdp hell hellp hW F.continuous.Icc_extend'.continuousOn x.property).congr_deriv
      (by rw [(hS F).1 x, IccExtend_of_mem hKT.le F x.property])
  have hleft : value (S F) ⟨K, le_rfl, hKT.le⟩ = 0 :=
    ((hS F).1 ⟨K, le_rfl, hKT.le⟩).trans (response_left hellK)
  have hright : value (S F) ⟨T, hKT.le, le_rfl⟩ * dp T - velocity (S F) ⟨T, hKT.le, le_rfl⟩ * d T = 0 :=
    (congrArg₂ (fun a b => a * dp T - b * d T)
      ((hS F).1 ⟨T, hKT.le, le_rfl⟩) ((hS F).2 ⟨T, hKT.le, le_rfl⟩)).trans
        (response_wronskian_right d dp ell ellp (IccExtend hKT.le F) K T)
  have hinterior : ∀ y ∈ Ioo K T, HasDerivAt (IccExtend hKT.le (velocity (S F)))
      (V y * IccExtend hKT.le (value (S F)) y + IccExtend hKT.le F y) y := fun y hy =>
    ((hasDerivWithinAt_velocity_of_rep hKT.le (S F) (fun x => ((hS F).2 x).symm) hsecond
      ⟨y, Ioo_subset_Icc_self hy⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).congr_deriv
        (by rw [IccExtend_of_mem hKT.le (value (S F)) (Ioo_subset_Icc_self hy),
          IccExtend_of_mem hKT.le F (Ioo_subset_Icc_self hy)])
  exact ⟨(hS F).1, (hS F).2,
    fun x => ((hS F).1 x).trans
      (ScalarMixedKernelIntegral.integralResponse_eq_response hdc hellc F.continuous.Icc_extend'.continuousOn x.property).symm,
    ⟨responseJet d dp ell ellp (IccExtend hKT.le F) K T, fun x => ((hS F).2 x).symm, hsecond⟩,
    hleft, hright,
    fun z hz hK hT => intrinsic_mixed_unique hKT hdc hdpc
      (fun y hy => (hd y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
      (fun y hy => (hdp y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
      hne z (S F) hz hinterior (hK.trans hleft.symm) (hT.trans hright.symm),
    fun z hz hK hT => intrinsic_mixed_unique_of_within_second hKT hdc hdpc
      (fun y hy => (hd y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
      (fun y hy => (hdp y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
      hne F z (S F) hz
      ⟨responseJet d dp ell ellp (IccExtend hKT.le F) K T, fun x => ((hS F).2 x).symm, hsecond⟩
      (hK.trans hleft.symm) (hT.trans hright.symm)⟩

end GiantVortex.ContinuousIntervalMixedInverse
end
