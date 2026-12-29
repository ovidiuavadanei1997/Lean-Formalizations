module

public import GiantVortex.RightTailCanonicalJets
public import GiantVortex.RightTailScalarBootstrap
public import GiantVortex.RightTailParameterBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual canonical almost-sharp scalar jets and forcing gaps, with a
single positive margin selected before all derivative orders. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace GiantVortex.RightTailCanonicalSharpForcing

open RightTailCanonicalInput RightTailCanonicalJets RightTailJetBounds
local notation "P" => Ioo (0 : ℝ) 4

/-- The fixed magnetic homogeneous rate. -/
@[expose] noncomputable def magneticRate : ℝ := Real.sqrt 2

/-- The source's common bootstrap margin, chosen before all orders. -/
@[expose] noncomputable def bootstrapMargin (c lower upper : ℝ) : ℝ :=
  min c (min lower (min magneticRate (2 * magneticRate - upper))) / 8

/-- The common forcing improvement margin, chosen before all orders. -/
@[expose] noncomputable def forcingMargin (c epsilon upper : ℝ) : ℝ :=
  min (c - epsilon) (2 * (magneticRate - epsilon) - upper)

/-- The literal gauge forcing after subtraction of the homogeneous equation. -/
@[expose] noncomputable def gaugeForcing (beta : P) (y : ℝ) : ℝ :=
  qGauge beta y * (interfaceOrbit beta).2 y

/-- The literal defect forcing, including its negative gauge square. -/
@[expose] noncomputable def defectForcing (beta : P) (y : ℝ) : ℝ :=
  qDefect beta y * eta beta y - (interfaceOrbit beta).2 y ^ 2

private theorem margins {c lower upper : ℝ} (hc : 0 < c) (hl : 0 < lower)
    (hu : upper < 2 * magneticRate) :
    0 < bootstrapMargin c lower upper ∧ bootstrapMargin c lower upper < c ∧
      bootstrapMargin c lower upper < lower ∧ bootstrapMargin c lower upper < magneticRate ∧
      0 < forcingMargin c (bootstrapMargin c lower upper) upper ∧
      forcingMargin c (bootstrapMargin c lower upper) upper ≤ c - bootstrapMargin c lower upper ∧
      forcingMargin c (bootstrapMargin c lower upper) upper ≤
        2 * (magneticRate - bootstrapMargin c lower upper) - upper := by
  have hm : 0 < magneticRate := Real.sqrt_pos.mpr (by norm_num)
  have hmin : 0 < min c (min lower (min magneticRate (2 * magneticRate - upper))) :=
    lt_min hc (lt_min hl (lt_min hm (sub_pos.mpr hu)))
  have hbc := min_le_left c (min lower (min magneticRate (2 * magneticRate - upper)))
  have hbl := (min_le_right c _).trans (min_le_left lower (min magneticRate (2 * magneticRate - upper)))
  have hbm := ((min_le_right c _).trans (min_le_right lower _)).trans (min_le_left magneticRate (2 * magneticRate - upper))
  have hbg := ((min_le_right c _).trans (min_le_right lower _)).trans (min_le_right magneticRate (2 * magneticRate - upper))
  have he : 0 < bootstrapMargin c lower upper := div_pos hmin (by norm_num)
  have hec : bootstrapMargin c lower upper < c := by dsimp only [bootstrapMargin];linarith only [hbc, hc]
  have hel : bootstrapMargin c lower upper < lower := by dsimp only [bootstrapMargin];linarith only [hbl, hl]
  have hem : bootstrapMargin c lower upper < magneticRate := by dsimp only [bootstrapMargin];linarith only [hbm, hm]
  have hgap : 0 < 2 * (magneticRate - bootstrapMargin c lower upper) - upper := by
    dsimp only [bootstrapMargin]
    linarith only [hbg, hu]
  exact ⟨he, hec, hel, hem, lt_min (sub_pos.mpr hec) hgap, min_le_left _ _, min_le_right _ _⟩

private theorem split_bounds {I : Type*} (f g : I → ℝ → ℝ) (p : I → ℝ)
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ 1,
      |iteratedDeriv k (f i) y| + |iteratedDeriv k (g i) y| ≤ C * Real.exp (-p i * y)) :
    (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ 1,
      |iteratedDeriv k (f i) y| ≤ C * Real.exp (-p i * y)) ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ 1,
      |iteratedDeriv k (g i) y| ≤ C * Real.exp (-p i * y)) := by
  constructor
  · intro k
    obtain ⟨C, hC, hh⟩ := hb k
    refine ⟨C, hC, ?_⟩
    intro i y hy
    linarith only [hh i y hy, abs_nonneg (iteratedDeriv k (g i) y)]
  · intro k
    obtain ⟨C, hC, hh⟩ := hb k
    refine ⟨C, hC, ?_⟩
    intro i y hy
    linarith only [hh i y hy, abs_nonneg (iteratedDeriv k (f i) y)]

private theorem zero_jet_bound {I : Type*} (p : I → ℝ) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ y ≥ 1,
      |iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) y| ≤ C * Real.exp (-p i * y) := by
  intro k
  refine ⟨1, by norm_num, ?_⟩
  intro i y _hy
  simp only [iteratedDeriv_fun_const_zero, abs_zero, one_mul]
  exact (Real.exp_pos _).le

/-- The actual canonical equations produce almost-sharp jets, the squared
magnetic forcing, and both strictly faster forcing families. All rate choices
precede all derivative orders; compactness supplies the physical mass margins. -/
theorem exists_uniform_sharp_forcing_jets (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ lower upper c : ℝ, 0 < lower ∧ upper < 2 * magneticRate ∧ 0 < c ∧
      (∀ beta ∈ closure J, lower ≤ Real.sqrt (2 * (beta : ℝ)) ∧
        Real.sqrt (2 * (beta : ℝ)) ≤ upper) ∧
      let epsilon := bootstrapMargin c lower upper
      let kappa := forcingMargin c epsilon upper
      0 < epsilon ∧ 0 < kappa ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
        |iteratedDeriv k (interfaceOrbit (beta : P)).2 y| ≤
          C * Real.exp (-(magneticRate - epsilon) * y)) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
        |iteratedDeriv k (fun t => (interfaceOrbit (beta : P)).2 t ^ 2) y| ≤
          C * Real.exp (-(2 * (magneticRate - epsilon)) * y)) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
        |iteratedDeriv k (eta (beta : P)) y| ≤
          C * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) - epsilon) * y)) ∧
      (∀ k : ℕ, ∃ F : ℝ, 0 < F ∧ ∀ beta : J, ∀ y ≥ 1,
        |iteratedDeriv k (gaugeForcing (beta : P)) y| ≤
          F * Real.exp (-(magneticRate + kappa) * y) ∧
        |iteratedDeriv k (defectForcing (beta : P)) y| ≤
          F * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y)) := by
  obtain ⟨lower, upper, hl, _hlu, hu, hmass⟩ :=
    RightTailParameterBounds.exists_uniform_defect_rate_margins J hJ
  obtain ⟨c, hc, hpair, hcoeffpair⟩ := exists_uniform_coarse_jets J hJ
  let epsilon := bootstrapMargin c lower upper
  let kappa := forcingMargin c epsilon upper
  let sigma := 2 * (magneticRate - epsilon)
  let G : J → ℝ → ℝ := fun beta => (interfaceOrbit (beta : P)).2
  let E : J → ℝ → ℝ := fun beta => eta (beta : P)
  let qG : J → ℝ → ℝ := fun beta => qGauge (beta : P)
  let qH : J → ℝ → ℝ := fun beta => qDefect (beta : P)
  let mu : J → ℝ := fun beta => Real.sqrt (2 * (beta : ℝ))
  have hmargin := margins hc hl hu
  have he : 0 < epsilon := hmargin.1
  have hel : epsilon < lower := hmargin.2.2.1
  have hem : epsilon < magneticRate := hmargin.2.2.2.1
  have hk : 0 < kappa := hmargin.2.2.2.2.1
  have hkc : kappa ≤ c - epsilon := hmargin.2.2.2.2.2.1
  have hks : kappa ≤ sigma - upper := hmargin.2.2.2.2.2.2
  have hsigma : upper < sigma := by linarith only [hk, hks]
  have hm : 0 < magneticRate := Real.sqrt_pos.mpr (by norm_num)
  have hmassJ (beta : J) : lower ≤ mu beta ∧ mu beta ≤ upper := hmass (beta : P) (subset_closure beta.property)
  have hsG (beta : J) : ContDiff ℝ ∞ (G beta) := (scalar_profiles_contDiff (beta : P)).2
  have hsE (beta : J) : ContDiff ℝ ∞ (E beta) := (scalar_profiles_contDiff (beta : P)).1
  have hsqG (beta : J) : ContDiff ℝ ∞ (qG beta) := (coefficients_contDiff (beta : P)).1
  have hsqH (beta : J) : ContDiff ℝ ∞ (qH beta) := (coefficients_contDiff (beta : P)).2
  obtain ⟨heCoarse, hgCoarse⟩ := split_bounds E G (fun _ => c) hpair
  obtain ⟨hqGCoarse, hqHCoarse⟩ := split_bounds qG qH (fun _ => c) hcoeffpair
  obtain ⟨CG, hCG, hGbase⟩ := first_jet_bound G (fun _ => c) 1 hgCoarse
  obtain ⟨CE, hCE, hEbase⟩ := first_jet_bound E (fun _ => c) 1 heCoarse
  obtain ⟨QG, hQG, hqG0⟩ := hqGCoarse 0
  obtain ⟨QH, hQH, hqH0⟩ := hqHCoarse 0
  have hGsharpBase := RightTailScalarBootstrap.exists_uniform_almost_sharp_bound_homogeneous
    (fun _ : J => magneticRate) G qG (by norm_num) hc he hem
    (fun _ => ⟨le_rfl, le_rfl⟩) hCG.le hQG.le
    (fun beta => contDiff_infty.mp (hsG beta) 2)
    (fun beta => (hsqG beta).continuous.continuousOn) hGbase
    (by simpa only [iteratedDeriv_zero] using hqG0)
    (fun beta y _hy => gauge_scalar_equation (beta : P) y)
  have hGcoeff := constant_add_raw_bound qG (fun _ => magneticRate ^ 2) (fun _ => c) 1 2
    (by norm_num) (by norm_num) (fun _ => hc.le)
    (fun _ => by dsimp only [magneticRate];rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)];norm_num) hsqG hqGCoarse
  have hGsharp := RightTailJetPropagation.exists_uniform_iterated_bound_of_second_order_equation
    G (fun beta y => magneticRate ^ 2 + qG beta y) (fun _ _ => 0)
    (fun _ => magneticRate - epsilon) 1 hsG
    (fun beta => contDiff_const.add (hsqG beta)) (fun _ => contDiff_const)
    (fun beta => by funext y;rw [gauge_scalar_equation];change magneticRate ^ 2 * G beta y + qG beta y * G beta y = _;ring)
    hGcoeff (zero_jet_bound _) hGsharpBase
  have hGsquareProduct := exists_uniform_product_bound G G
    (fun _ => magneticRate - epsilon) (fun _ => magneticRate - epsilon) 1 hsG hsG hGsharp hGsharp
  have hGsquare : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
      |iteratedDeriv k (fun t => G beta t ^ 2) y| ≤ C * Real.exp (-sigma * y) := by
    simpa only [sigma, two_mul, pow_two] using hGsquareProduct
  have hNegativeSquare := exists_uniform_const_mul_bound (fun beta t => G beta t ^ 2)
    (fun _ => (-1 : ℝ)) (fun _ => sigma) 1 1 (by norm_num) (fun _ => by norm_num) hGsquare
  have hNeg : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ beta : J, ∀ y ≥ 1,
      |iteratedDeriv k (fun t => -(G beta t ^ 2)) y| ≤ C * Real.exp (-sigma * y) := by
    simpa only [neg_one_mul] using hNegativeSquare
  obtain ⟨R, hR, hR0⟩ := hNeg 0
  have hEsharpBase := RightTailScalarBootstrap.exists_uniform_almost_sharp_bound
    mu (fun _ => sigma) E qH (fun beta t => -(G beta t ^ 2)) (by norm_num) hc he hel hmassJ
    (fun beta => (hmassJ beta).2.trans_lt hsigma) hCE.le hQH.le hR.le
    (fun beta => contDiff_infty.mp (hsE beta) 2)
    (fun beta => (hsqH beta).continuous.continuousOn)
    (fun beta => ((hsG beta).pow 2).neg.continuous.continuousOn) hEbase
    (by simpa only [iteratedDeriv_zero] using hqH0)
    (by simpa only [iteratedDeriv_zero] using hR0)
    (fun beta y _hy => by rw [defect_scalar_equation];ring)
  have hEcoeff := constant_add_raw_bound qH (fun beta => mu beta ^ 2) (fun _ => c) 1 8
    (by norm_num) (by norm_num) (fun _ => hc.le)
    (fun beta => by
      dsimp only [mu]
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (beta : P).property.1.le), abs_of_nonneg
        (mul_nonneg (by norm_num) (beta : P).property.1.le)]
      linarith only [(beta : P).property.2]) hsqH hqHCoarse
  have hNegE := exists_uniform_bound_of_rate_le _ (fun _ : J => sigma) (fun beta => mu beta - epsilon) 1
    (by norm_num) (fun beta => by linarith only [(hmassJ beta).2, hsigma, he]) hNeg
  have hEsharp := RightTailJetPropagation.exists_uniform_iterated_bound_of_second_order_equation
    E (fun beta y => mu beta ^ 2 + qH beta y) (fun beta t => -(G beta t ^ 2))
    (fun beta => mu beta - epsilon) 1 hsE (fun beta => contDiff_const.add (hsqH beta))
    (fun beta => ((hsG beta).pow 2).neg)
    (fun beta => by funext y;rw [defect_scalar_equation];ring) hEcoeff hNegE hEsharpBase
  have hfGProduct := exists_uniform_product_bound qG G (fun _ => c) (fun _ => magneticRate - epsilon)
    1 hsqG hsG hqGCoarse hGsharp
  have hfG := exists_uniform_bound_of_rate_le _ _ (fun _ : J => magneticRate + kappa) 1
    (by norm_num) (fun _ => by linarith only [hkc]) hfGProduct
  have hfHProduct := exists_uniform_product_bound qH E (fun _ => c) (fun beta => mu beta - epsilon)
    1 hsqH hsE hqHCoarse hEsharp
  have hfH1 := exists_uniform_bound_of_rate_le _ _ (fun beta : J => mu beta + kappa) 1
    (by norm_num) (fun _ => by linarith only [hkc]) hfHProduct
  have hfH2 := exists_uniform_bound_of_rate_le _ (fun _ : J => sigma) (fun beta => mu beta + kappa) 1
    (by norm_num) (fun beta => by linarith only [hks, (hmassJ beta).2]) hNeg
  have hfH := exists_uniform_sum_bound _ _ (fun beta : J => mu beta + kappa) 1
    (fun beta => (hsqH beta).mul (hsE beta)) (fun beta => ((hsG beta).pow 2).neg) hfH1 hfH2
  refine ⟨lower, upper, c, hl, hu, hc, hmass, he, hk, hGsharp, hGsquare, hEsharp, ?_⟩
  intro k
  obtain ⟨A, hA, ha⟩ := hfG k
  obtain ⟨B, hB, hb⟩ := hfH k
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro beta y hy
  constructor
  · exact (ha beta y hy).trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) (Real.exp_pos _).le)
  · have h := hb beta y hy
    change |iteratedDeriv k (defectForcing (beta : P)) y| ≤ _ at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) (Real.exp_pos _).le)

/-- Both literal forcing families are globally smooth. -/
theorem forcing_contDiff (beta : P) :
    ContDiff ℝ ∞ (gaugeForcing beta) ∧ ContDiff ℝ ∞ (defectForcing beta) := by
  have hs := scalar_profiles_contDiff beta
  have hq := coefficients_contDiff beta
  exact ⟨hq.1.mul hs.2, (hq.2.mul hs.1).sub (hs.2.pow 2)⟩

/-- The actual homogeneous equations have exactly these forcing functions. -/
theorem scalar_forcing_equations (beta : P) (y : ℝ) :
    deriv (deriv (interfaceOrbit beta).2) y =
      magneticRate ^ 2 * (interfaceOrbit beta).2 y + gaugeForcing beta y ∧
    deriv (deriv (eta beta)) y =
      (Real.sqrt (2 * (beta : ℝ))) ^ 2 * eta beta y + defectForcing beta y := by
  constructor
  · exact gauge_scalar_equation beta y
  · rw [defect_scalar_equation]
    dsimp only [defectForcing]
    ring

/-- The literal source forcings are strictly negative on the full real line. -/
theorem forcing_neg (beta : P) (y : ℝ) :
    gaugeForcing beta y < 0 ∧ defectForcing beta y < 0 := by
  have hs := scalar_signs beta y
  have hq : -4 * eta beta y + 2 * eta beta y ^ 2 < 0 := by
    nlinarith only [hs.1, hs.2.1]
  have hg : 0 < (interfaceOrbit beta).2 y ^ 2 := sq_pos_of_pos hs.2.2.1
  have hfirst : (interfaceOrbit beta).2 y ^ 2 * (eta beta y - 1) < 0 :=
    mul_neg_of_pos_of_neg hg (sub_neg.mpr hs.2.1)
  have hsecond : (beta : ℝ) * eta beta y ^ 2 * (eta beta y - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg beta.property.1.le (sq_nonneg _))
      (by linarith only [hs.2.1])
  constructor
  · exact mul_neg_of_neg_of_pos hq hs.2.2.1
  · have heq : defectForcing beta y =
        (interfaceOrbit beta).2 y ^ 2 * (eta beta y - 1) +
          (beta : ℝ) * eta beta y ^ 2 * (eta beta y - 3) := by
      dsimp only [defectForcing, qDefect]
      ring
    rw [heq]
    linarith only [hfirst, hsecond]

/-- The simple application surface for actual sharp coefficient integration:
one positive gap works for every differentiated forcing on the fixed ray. -/
theorem exists_uniform_forcing_gap (J : Set P) (hJ : IsCompact (closure J)) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ k : ℕ, ∃ F : ℝ, 0 < F ∧
      ∀ beta : J, ∀ y ≥ 1,
        |iteratedDeriv k (gaugeForcing (beta : P)) y| ≤
          F * Real.exp (-(magneticRate + kappa) * y) ∧
        |iteratedDeriv k (defectForcing (beta : P)) y| ≤
          F * Real.exp (-(Real.sqrt (2 * (beta : ℝ)) + kappa) * y) := by
  obtain ⟨lower, upper, c, _hl, _hu, _hc, _hmass, _he, hk, _hG, _hG2, _hE, hf⟩ :=
    exists_uniform_sharp_forcing_jets J hJ
  exact ⟨forcingMargin c (bootstrapMargin c lower upper) upper, hk, hf⟩

end GiantVortex.RightTailCanonicalSharpForcing

end
