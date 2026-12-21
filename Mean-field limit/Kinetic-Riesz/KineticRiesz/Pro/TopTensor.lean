module

public import KineticRiesz.Pro.TopP12
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Reduction of the two tensors to scalar amplitudes
The linear coordinate map is injective by multilinearity. Any linear left
inverse supplies reconstruction tensors, fixed before the singular time
difference is chosen. This avoids losing the factor τ−u in the C² norm. -/

set_option autoImplicit false

@[expose] public section
namespace KineticRiesz.Pro.Top

open MeasureTheory Set Metric Filter Topology MvPolynomial
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneO.Packet
open KineticRiesz.Impl.LaneH.Packet.TopCarrier KineticRiesz.Impl.LaneSF.Packet.TopOrder
open KineticRiesz.Impl.LaneSF.Packet.CoeffC2
open KineticRiesz.Impl.LaneM.Packet.TopEvalBound KineticRiesz.Impl.LaneM.Packet.TopAffine
open scoped ContDiff Nat

variable {d m : ℕ} {K : ℝ} {Y W : Phase d → Pos d} {G : Phase d → ℝ}

variable {j : ℕ}

abbrev Index (d j : ℕ) := Fin d × (Fin j → Fin d)

/-- One coordinate on a field jet. -/
noncomputable def entry (i : Index d j) : FTen d j →L[ℝ] ℝ :=
  (innerSL ℝ (eV i.1)).comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Pos d) (Pos d)
      (fun q => eV (i.2 q)))

theorem eq_zero_of_entry_zero (M : FTen d j) (h : ∀ i : Index d j, entry i M = 0) : M = 0 := by
  have hz : ∀ σ : Fin j → Fin d, M (fun q => eV (σ q)) = 0 := by
    intro σ
    rw [eq_sum_inner_smul (M _)]
    exact Finset.sum_eq_zero fun a _ => by
      rw [show inner ℝ (eV a) (M (fun q => eV (σ q))) = 0 from h (a,σ), zero_smul]
  refine ContinuousMultilinearMap.ext fun x => ?_
  have he : x = fun q => ∑ a, inner ℝ (eV a) (x q) • eV a :=
    funext fun q => eq_sum_inner_smul (x q)
  conv_lhs => rw [he]
  rw [M.map_sum (fun q a => inner ℝ (eV a) (x q) • eV a)]
  exact Finset.sum_eq_zero fun σ _ => by
    rw [M.map_smul_univ (fun q => inner ℝ (eV (σ q)) (x q)) (fun q => eV (σ q)), hz, smul_zero]

/-- The reconstruction tensors and their common norm bound do not depend
on the force, the parameters of the solution or the time difference. -/
theorem reconstruct (d j : ℕ) :
    ∃ (T : Index d j → FTen d j) (N : ℝ), 0 ≤ N ∧ (∀ i, ‖T i‖ ≤ N) ∧
      ∀ M : FTen d j, M = ∑ i, entry i M • T i := by
  classical
  let L : FTen d j →ₗ[ℝ] (Index d j → ℝ) := LinearMap.pi fun i => (entry i).toLinearMap
  have hi : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr <| by
    rw [injective_iff_map_eq_zero]
    exact fun M h => eq_zero_of_entry_zero M fun i => congrFun h i
  obtain ⟨P,hP⟩ := L.exists_leftInverse_of_injective hi
  let T := fun i : Index d j => P (Pi.single i 1)
  obtain ⟨N,hN⟩ := (Set.finite_range fun i => ‖T i‖).bddAbove
  refine ⟨T, max 0 N, le_max_left _ _, fun i => (hN ⟨i,rfl⟩).trans (le_max_right _ _), ?_⟩
  intro M
  have he : L M = ∑ i, entry i M • Pi.single i (1 : ℝ) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [L]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  calc M = P (L M) := (congrArg (fun Q : FTen d j →ₗ[ℝ] FTen d j => Q M) hP).symm
       _ = _ := by rw [he,map_sum]; simp only [map_smul,T]

/-- Product rule for pointwise evaluation of two twice-differentiable maps. -/
theorem ck_apply {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E →L[ℝ] F} {g : X → E} {A B : ℝ} (hf : CkBOn 2 A f) (hg : CkBOn 2 B g) :
    CkBOn 2 (4 * (A * B)) (fun x => f x (g x)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf.2 0 (by omega) 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg.2 0 (by omega) 0)
  refine ⟨hf.1.clm_apply hg.1, fun j hj x => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply hf.1 hg.1 x (n := j) (by exact_mod_cast hj)).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.1 hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 i (by omega) x)
          (hg.2 (j - i) (by omega) x) (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = 2 ^ j * (A * B) := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ 4 * (A * B) := mul_le_mul_of_nonneg_right (by interval_cases j <;> norm_num) (mul_nonneg hA hB)

theorem ck_apply_const {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E →L[ℝ] F} {c : E} {A N : ℝ} (hf : CkBOn 2 A f) (hc : ‖c‖ ≤ N) :
    CkBOn 2 (N * A) (fun x => f x c) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf.2 0 (by omega) 0)
  refine ⟨hf.1.clm_apply contDiff_const, fun i hi x => ?_⟩
  exact (norm_iteratedFDeriv_clm_apply_const hf.1.contDiffAt (n := i) (by exact_mod_cast hi)).trans
    (mul_le_mul hc (hf.2 i hi x) (norm_nonneg _) ((norm_nonneg _).trans hc))

#print axioms reconstruct
end KineticRiesz.Pro.Top
end
