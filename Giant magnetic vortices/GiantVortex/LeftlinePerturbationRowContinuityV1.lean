module

public import GiantVortex.LeftlinePerturbationGaussianRowsV1
public import GiantVortex.LeftlineActualKernelParameterContinuityV1

/-! Joint parameter/spatial continuity of the actual positive-sign
perturbation row, with both actual D and actual q families supplied. -/

public section

open Set

namespace GiantVortex.LeftlinePerturbationRowContinuityV1

open LeftlinePerturbationGaussianRowsV1 ActualKernelParameterContinuity

theorem shiftedPerturbationRow_joint_continuous {A : Type*} [TopologicalSpace A]
    {κ X : ℝ} (D : A → C(Iic (-κ), ℝ)) (q : A → C(Iic (-X), ℝ))
    (hD : Continuous (fun p : A × Iic (-κ) => D p.1 p.2))
    (hDpos : ∀ a z, 0 < D a z)
    (hq : Continuous (fun p : A × Iic (-X) => q p.1 p.2)) :
    Continuous (fun p : A × (Ici X × Ici (0 : ℝ)) =>
      shiftedPerturbationRow (D p.1) (q p.1) p.2.1 (p.2.2 : ℝ)) := by
  have ht : Continuous (fun p : A × (Ici X × Ici (0 : ℝ)) =>
      -(X + (p.2.2 : ℝ))) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_snd.snd)).neg
  have hy : Continuous (fun p : A × (Ici X × Ici (0 : ℝ)) => -(p.2.1 : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd.fst).neg
  have hk := (kernel_family_joint_continuous D hD hDpos).comp
    (continuous_fst.prodMk (hy.prodMk ht))
  have hqc := (clamp_family_joint_continuous q hq).comp
    (continuous_fst.prodMk ht)
  exact hk.mul hqc

end GiantVortex.LeftlinePerturbationRowContinuityV1

end
