module

public import GiantVortex.RadialPowerOriginJets
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise power estimates from the scalar radial equation. -/

public section
open Set Filter
open scoped Topology
namespace GiantVortex.RadialOrigin

theorem radial_flux_deriv_eq {f : ℝ → ℝ} {r P : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hr : 0 < r)
    (heq : r ^ 2 * deriv (deriv f) r + r * deriv f r = P * f r) :
    deriv (fun s => s * deriv f s) r = P * f r / r := by
  have hd := ((hasDerivAt_id r).mul
    (((hf.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt)).deriv
  apply (eq_div_iff hr.ne').mpr
  rw [show deriv (fun s => s * deriv f s) r = deriv f r + r * deriv (deriv f) r by
    simpa only [one_mul, id_eq, Pi.mul_def] using hd]
  calc
    _ = r ^ 2 * deriv (deriv f) r + r * deriv f r := by ring
    _ = P * f r := heq

theorem power_flux_deriv_bound {f : ℝ → ℝ} {r P K A σ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hr : 0 < r) (hK : 0 ≤ K)
    (heq : r ^ 2 * deriv (deriv f) r + r * deriv f r = P * f r)
    (hP : |P| ≤ K) (hvalue : |f r| ≤ A * r ^ σ) :
    |deriv (fun s => s * deriv f s) r| ≤ K * A * r ^ (σ - 1) := by
  rw [radial_flux_deriv_eq hf hr heq, abs_div, abs_mul, abs_of_pos hr,
    Real.rpow_sub hr, Real.rpow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by simpa only [mul_assoc] using mul_le_mul hP hvalue (abs_nonneg _) hK) hr.le

theorem second_jet_bound_of_radial_power {r P K A D σ f v z : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (heq : r ^ 2 * z + r * v = P * f) (hP : |P| ≤ K)
    (hf : |f| ≤ A * r ^ σ) (hv : |v| ≤ D * r ^ (σ - 1)) :
    |z| ≤ (K * A + D) * r ^ (σ - 2) := by
  have hmul := congrArg abs (eq_sub_of_add_eq heq)
  have hb : r ^ 2 * |z| ≤ K * (A * r ^ σ) + r * (D * r ^ (σ - 1)) := by
    calc
      _ = |P * f - r * v| := by simpa only [abs_mul, abs_of_nonneg (sq_nonneg r)] using hmul
      _ ≤ |P * f| + |r * v| := abs_sub _ _
      _ ≤ K * (A * r ^ σ) + r * (D * r ^ (σ - 1)) := by
        simpa only [abs_mul, abs_of_pos hr] using
          add_le_add (mul_le_mul hP hf (abs_nonneg f) hK)
            (mul_le_mul_of_nonneg_left hv hr.le)
  rw [Real.rpow_sub hr, Real.rpow_two, ← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  calc
    _ = r ^ 2 * |z| := by ring
    _ ≤ K * (A * r ^ σ) + r * (D * r ^ (σ - 1)) := hb
    _ = (K * A + D) * r ^ σ := by
      rw [Real.rpow_sub hr, Real.rpow_one]
      field_simp [hr.ne']

theorem power_jets_of_radial_equation {f P : ℝ → ℝ} {ρ K A σ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hσ : 0 < σ) (hK : 0 ≤ K)
    (hzero : Tendsto (fun r => r * deriv f r) (𝓝[>] 0) (𝓝 0))
    (heq : ∀ r ∈ Ioc 0 ρ,
      r ^ 2 * deriv (deriv f) r + r * deriv f r = P r * f r)
    (hP : ∀ r ∈ Ioc 0 ρ, |P r| ≤ K)
    (hvalue : ∀ r ∈ Ioc 0 ρ, |f r| ≤ A * r ^ σ) :
    ∀ r ∈ Ioc 0 ρ,
      |deriv f r| ≤ (K * A / σ) * r ^ (σ - 1) ∧
      |deriv (deriv f) r| ≤ (K * A + K * A / σ) * r ^ (σ - 2) := by
  have hfirst := deriv_bound_of_power_flux hf hσ hzero
    (fun r hr => power_flux_deriv_bound hf hr.1 hK (heq r hr) (hP r hr) (hvalue r hr))
  exact fun r hr => ⟨hfirst r hr,
    second_jet_bound_of_radial_power hr.1 hK (heq r hr) (hP r hr)
      (hvalue r hr) (hfirst r hr)⟩

end GiantVortex.RadialOrigin
end
