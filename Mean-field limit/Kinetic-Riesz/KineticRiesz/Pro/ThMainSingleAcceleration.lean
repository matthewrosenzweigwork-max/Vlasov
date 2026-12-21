module


public import KineticRiesz.Pro.ThMainZeroTV
public import KineticRiesz.Pro.ThMainReduction
public import KineticRiesz.Impl.LaneA.LemEstCloseQ0
public import KineticRiesz.Pro.ClassSurvivalClose
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Pro.ClassSurvival
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
variable {β η lam A A' A'' R θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClass
variable {c Tst : ℝ} {h : Phase d → ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneA.ThClassStab
variable {h0 : 2*0 ≤ d}
variable {Y : ℝ → Config d N → Config d N} {S : Set (Config d N)}
  {acc : ℝ → Config d N → Fin N → Pos d} {K : Set (Pos d)}
  {δ Csp : ℝ} {sd : Fin N → Fin 0 → ℕ} {m₀ : ℕ}


theorem single_acceleration_bound (hn : 0 < N) (sd : Fin N → Fin 0 → ℕ)
    (exc : Finset (Fin N)) (Z : Config d N) (i : Fin N)
    (Ψ : Fin N → ℝ → ℝ → Phase d → Phase d) (t : ℝ)
    (hν : ∀ j, densMeas (compDens f Ψ j t) = pushDensity f Φ t)
    {B : ℝ} (hB : ∀ x, ‖rieszField s ((pushDensity f Φ t).map Prod.fst) x‖ ≤ B) :
    ‖accR s h0 N sd exc (fun j => (Z j).1) i -
      rieszField s ((pushDensity f Φ t).map Prod.fst) (Z i).1‖ ≤
      (N:ℝ)⁻¹ * |B| + ‖fluct s h0 N sd f Ψ t i (Z i) Z‖ := by
  let F := rieszField s ((pushDensity f Φ t).map Prod.fst) (Z i).1
  have hF : F = ∫ y, rieszForce s ((Z i).1-y.1) ∂pushDensity f Φ t :=
    integral_map measurable_fst.aemeasurable
      (((KineticRiesz.LaneA.measurable_rieszForce s).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hker (j : Fin N) :
      centeredKernel f N sd Ψ (angAvgForce s 0 h0) j t (Z i) (Z j) =
        rieszForce s ((Z i).1 - (Z j).1) - F := by
    simp only [centeredKernel,weight_single,angular_single,hν,mul_inv_cancel₀ hn0.ne',
      one_smul,hF]
  have hcard : ((Finset.univ.erase i).card:ℝ) = (N:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn,Nat.cast_one]
  have he : accR s h0 N sd exc (fun j => (Z j).1) i - F =
      fluct s h0 N sd f Ψ t i (Z i) Z - (N:ℝ)⁻¹ • F := by
    simp only [fluct,hker,Finset.sum_sub_distrib,Finset.sum_const,acc_single,smul_sub]
    rw [← sub_add_eq_sub_sub,← smul_add,← Nat.cast_smul_eq_nsmul ℝ,hcard,
      sub_smul,one_smul,sub_add_cancel,inv_smul_smul₀ hn0.ne']
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹),add_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((hB _).trans (le_abs_self _)) (by positivity)) _

#print axioms single_acceleration_bound

end KineticRiesz.Pro.ThMain
