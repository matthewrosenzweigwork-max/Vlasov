module
public import KineticRiesz.Ext.KRTight.CutFinite
public import KineticRiesz.Ext.KRTight.Cutoff

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d m N : ℕ} {q : ℝ} {T : ℝ≥0}
  {ψ : Phase d → ℝ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {Kl : ℕ → Pos d → Pos d} {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)}
  {f : ℝ → Phase d → ℝ}

def cutEmp (Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ)
    (ρ : Phase d → ℝ) (Z : Config d N) (x : Pos d) : Pos d :=
  (Real.sqrt N)⁻¹ • ∑ j, (cutKernel Kt ψ R x (Z j) - ∫ y, ρ y • cutKernel Kt ψ R x y)

def cutCorrection (Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ)
    (Z : Config d N) (i : Fin N) : Pos d :=
  (Real.sqrt N)⁻¹ • ((((N:ℝ)-1)⁻¹) • ∑ j ∈ Finset.univ.filter (· ≠ i),
    cutKernel Kt ψ R (Z i).1 (Z j) - cutKernel Kt ψ R (Z i).1 (Z i))

theorem cutCentered_eq (Kt : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ)
    (ρ : Phase d → ℝ) (hN : 2 ≤ N) (Z : Config d N) (i : Fin N) :
    cutCentered Kt ψ R ρ Z i =
      cutEmp Kt ψ R ρ Z (Z i).1 + cutCorrection Kt ψ R Z i := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hN0 : (0:ℝ) < N := by linarith
  let s := Real.sqrt N
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
  have hns : (N:ℝ) = s ^ 2 := (Real.sq_sqrt hN0.le).symm
  let A := fun j => cutKernel Kt ψ R (Z i).1 (Z j)
  let M := ∫ y, ρ y • cutKernel Kt ψ R (Z i).1 y
  unfold cutCentered cutEmp cutCorrection
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.filter_ne' Finset.univ i, ← Finset.sum_erase_add Finset.univ A (Finset.mem_univ i)]
  let V := ∑ j ∈ Finset.univ.erase i, A j
  change s • (((N:ℝ)-1)⁻¹ • V - M) =
    s⁻¹ • (V + A i - N • M) + s⁻¹ • (((N:ℝ)-1)⁻¹ • V - A i)
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  have hh : ((N:ℝ)-1) ≠ 0 := by linarith
  have hv : s⁻¹ * (1 + ((N:ℝ)-1)⁻¹) = s * ((N:ℝ)-1)⁻¹ := by
    field_simp
    nlinarith
  have hm : s⁻¹ * (N:ℝ) = s := by field_simp; nlinarith
  rw [← smul_add, show V + A i - (N:ℝ) • M + (((N:ℝ)-1)⁻¹ • V - A i) =
    (1+((N:ℝ)-1)⁻¹) • V - (N:ℝ) • M from by module,
    smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, hv, hm]

theorem cutCorrection_le {Kt : Pos d → Pos d} {C : ℝ}
    (hC : ∀ y, ‖Kt y‖ ≤ C) (hψ : IsPhaseCutoff ψ) (R : ℝ)
    (hN : 2 ≤ N) (Z : Config d N) (i : Fin N) :
    ‖cutCorrection Kt ψ R Z i‖ ≤ (Real.sqrt N)⁻¹ * (C + C) := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hb (j : Fin N) : ‖cutKernel Kt ψ R (Z i).1 (Z j)‖ ≤ C := by
    rw [cutKernel,norm_smul, Real.norm_of_nonneg (hψ.2.1 _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ.2.1 _).2).trans (hC _)
  rw [cutCorrection,norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add ?_ (hb i))) (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hN1.le)),
    inv_mul_le_iff₀ (by linarith), Finset.filter_ne' Finset.univ i]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hb j)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]

#print axioms cutCentered_eq
#print axioms cutCorrection_le
end KineticRiesz.Pro.Tagged
