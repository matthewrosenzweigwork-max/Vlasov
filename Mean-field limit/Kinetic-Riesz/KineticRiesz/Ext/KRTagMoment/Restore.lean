module
public import KineticRiesz.Ext.KRTagMoment.Diagonal
public import KineticRiesz.Pro.MainCThird
/-! Ordered partner decomposition for a fixed tagged label, lines 3547–3549 and 3578–3585. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d N : ℕ} (K : Pos d → Pos d) (ρ : Phase d → ℝ)
    (b : Phase d → Phase d → Pos d)

def errorForce (K : Pos d → Pos d) (ρ : Phase d → ℝ) (Z : Config d N) (i : Fin N) :=
  (newtonField K Z i).2 - vlasovForce K ρ (Z i).1

def tagDerivative (K : Pos d → Pos d) (ρ : Phase d → ℝ) (b : Phase d → Phase d → Pos d)
    (i : Fin N) (Z : Config d N) :=
  (Real.sqrt N / (N-1:ℝ)) • ∑ j ∈ Finset.univ.erase i,
    velPairFDeriv b (Z i) (Z j) (errorForce K ρ Z i,errorForce K ρ Z j)

theorem errorForce_eq (hN : 2 ≤ N) (Z : Config d N) (i : Fin N) :
    errorForce K ρ Z i = ((N:ℝ)-1)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, drift K ρ (Z i) (Z j) := by
  have h := congrArg Prod.snd (KineticRiesz.Pro.MainC.kick_sum K ρ hN Z i)
  change _ = ((N:ℝ)-1)⁻¹ • (∑ j ∈ Finset.univ.erase i, MainC.kick K ρ (Z i) (Z j)).2 at h
  rw [Prod.snd_sum] at h
  exact h

theorem error_pair (hN : 2 ≤ N) (Z : Config d N) (i j : Fin N) (hij : i ≠ j) :
    velPairFDeriv b (Z i) (Z j) (errorForce K ρ Z i,errorForce K ρ Z j) =
      ((N:ℝ)-1)⁻¹ • (diag K ρ b (Z i) (Z j) +
        ∑ k ∈ (Finset.univ.erase i).erase j, kick K ρ b (Z i) (Z j) (Z k)) := by
  let V (i j k : Fin N) := (drift K ρ (Z i) (Z k),drift K ρ (Z j) (Z k))
  have hji' := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  have hij' := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩
  have hp : (errorForce K ρ Z i,errorForce K ρ Z j) = ((N:ℝ)-1)⁻¹ •
      ((drift K ρ (Z i) (Z j),drift K ρ (Z j) (Z i)) +
      ∑ k ∈ (Finset.univ.erase i).erase j, V i j k) := by
    rw [errorForce_eq K ρ hN,errorForce_eq K ρ hN]
    have he : (∑ k ∈ (Finset.univ.erase i).erase j, V i j k) =
        (∑ k ∈ (Finset.univ.erase i).erase j, drift K ρ (Z i) (Z k),
          ∑ k ∈ (Finset.univ.erase i).erase j, drift K ρ (Z j) (Z k)) := by
      ext1
      · rw [Prod.fst_sum]
      · rw [Prod.snd_sum]
    rw [he,Prod.mk_add_mk,Finset.add_sum_erase _ (fun k => drift K ρ (Z i) (Z k)) hji',
      Finset.erase_right_comm,Finset.add_sum_erase _ (fun k => drift K ρ (Z j) (Z k)) hij']
    rfl
  rw [hp,map_smul,map_add,map_sum]
  rfl

theorem mean_count (Z : Config d N) (i : Fin N) (g : Phase d → Pos d) :
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, g (Z k) =
      ((N-2:ℕ):ℝ) • ∑ k ∈ Finset.univ.erase i, g (Z k) := by
  let A := Finset.univ.erase i
  have hc (k : Fin N) (hk : k ∈ A) : (A.erase k).card = N-2 := by
    rw [Finset.card_erase_of_mem hk]
    unfold A
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have he : ∀ j, A.erase j = A.filter (· ≠ j) := fun j => by ext; simp [and_comm]
  change ∑ j ∈ A, ∑ k ∈ A.erase j, g (Z k) = _
  simp_rw [he,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hf : A.filter (fun j => k ≠ j) = A.erase k := by ext; simp [and_comm, ne_comm]
  rw [← Finset.sum_filter,hf,Finset.sum_const,hc k hk,Nat.cast_smul_eq_nsmul]

def tagDiag (K : Pos d → Pos d) (ρ : Phase d → ℝ) (b : Phase d → Phase d → Pos d)
    (i : Fin N) (Z : Config d N) :=
  (Real.sqrt N * (((N:ℝ)-1)⁻¹)^2) • ∑ j ∈ Finset.univ.erase i, diag K ρ b (Z i) (Z j)

def tagMean (K : Pos d → Pos d) (ρ : Phase d → ℝ) (b : Phase d → Phase d → Pos d)
    (i : Fin N) (Z : Config d N) :=
  (((N-2:ℕ):ℝ) / (N-1:ℝ)) •
    ((Real.sqrt N / (N-1:ℝ)) • ∑ j ∈ Finset.univ.erase i,
      cutoffMean (densMeas ρ) (kick K ρ b) (Z i) (Z j))

theorem restore (hN : 2 ≤ N) (i : Fin N) :
    tagDerivative K ρ b i = tagDiag K ρ b i + tagMean K ρ b i +
      doubleSum (cutoffRest (densMeas ρ) (kick K ρ b)) i := by
  funext Z
  have hsum := Finset.sum_congr (s₁ := Finset.univ.erase i) rfl (fun j hj =>
    error_pair K ρ b hN Z i j (Finset.mem_erase.mp hj).1.symm)
  simp only [Pi.add_apply,tagDerivative,hsum,← Finset.smul_sum,Finset.sum_add_distrib,tagDiag,
    tagMean,doubleSum,cutoffRest,Finset.filter_ne',Finset.sum_sub_distrib,
    mean_count Z i (cutoffMean (densMeas ρ) (kick K ρ b) (Z i)),div_eq_mul_inv]
  module

#print axioms restore
end KineticRiesz.Pro.Tagged
