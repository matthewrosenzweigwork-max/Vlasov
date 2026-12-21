module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyFinite
public import KineticRiesz.Impl.LaneG.FailEntGrpBlocks
public import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set InformationTheory KineticRiesz
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d N k : ℕ}

/-- Every ordered injection of the same number of labels is realized by a
permutation of the original full configuration. -/
theorem exists_perm_between_embeddings {α β : Type*} [Fintype α] [Fintype β] (a b : α ↪ β) :
    ∃ σ : Equiv.Perm β, ∀ i, σ (a i) = b i := by
  classical
  let I := Set.range a
  let F := fun z : β => if hz : z ∈ I then b (a.toEquivRange.symm ⟨z,hz⟩) else z
  have hinj : Set.InjOn F I := by
    intro x hx y hy he
    change (if hx' : x ∈ I then b (a.toEquivRange.symm ⟨x,hx'⟩) else x) =
      (if hy' : y ∈ I then b (a.toEquivRange.symm ⟨y,hy'⟩) else y) at he
    rw [dite_eq_left hx,dite_eq_left hy] at he
    exact congrArg Subtype.val (a.toEquivRange.symm.injective (b.injective he))
  let U := (Finset.univ : Finset β)
  have hU : Fintype.card β = U.card := by simp [U]
  have hm : I.MapsTo F U := fun z _ => Finset.mem_univ (F z)
  obtain ⟨e,he⟩ := hm.exists_equiv_extend_of_card_eq hU hinj
  let E : (↑U) ≃ β := ⟨Subtype.val,fun z => ⟨z,Finset.mem_univ z⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨e.trans E,fun i => ?_⟩
  change (e (a i) : β) = b i
  rw [he (a i) (Set.mem_range_self i)]
  simp [F, I]

theorem label_injection_map_eq_margLE {P : Measure (Config d N)} (hP : IsSymmetric P) (hk : k ≤ N)
    (g : Fin k ↪ Fin N) : P.map (fun Z i => Z (g i)) = margLE k hk P := by
  let a : Fin k ↪ Fin N := ⟨Fin.castLE hk,Fin.castLE_injective hk⟩
  obtain ⟨σ,hσ⟩ := exists_perm_between_embeddings a g
  have hm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 (fun i => measurable_pi_apply _)
  have hσm : Measurable (fun (Z : Config d N) => Z ∘ σ) :=
    measurable_pi_iff.2 (fun i => measurable_pi_apply _)
  unfold margLE
  conv_rhs => rw [← hP σ,Measure.map_map hm hσm]
  congr 1
  funext Z i
  change Z (g i) = Z (σ (a i))
  rw [hσ]

theorem div_times_block_kl_le {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hP : IsSymmetric P) {f : Phase d → ℝ} (hf : IsProbDensity f) (hk : k ≤ N) :
    ((N / k : ℕ) : ℝ≥0∞) * klDiv (margLE k hk P) (prodLaw f k) ≤ klDiv P (prodLaw f N) := by
  let n := N / k
  let a : Fin n × Fin k ↪ Fin N := ⟨fun p => Fin.castLE (Nat.div_mul_le_self N k) (finProdFinEquiv p),
    (Fin.castLE_injective _).comp finProdFinEquiv.injective⟩
  let nB := fun (Z : Config d N) (i : Fin n) (j : Fin k) => Z (a (i,j))
  let W := P.map nB
  have hm : Measurable nB := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply _
  have : IsProbabilityMeasure (densMeas f) := LaneE.densMeas_isProbabilityMeasure hf
  have : IsProbabilityMeasure (prodLaw f N) := LaneE.prodLaw_isProbabilityMeasure hf N
  have : IsProbabilityMeasure (prodLaw f k) := LaneE.prodLaw_isProbabilityMeasure hf k
  have hWp : IsProbabilityMeasure W := ⟨by
    change (P.map nB) univ = 1
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have href : (prodLaw f N).map nB = Measure.pi (fun _ : Fin n => prodLaw f k) := by
    let e := MeasurableEquiv.curry (Fin n) (Fin k) (Phase d)
    have ha : Measurable (fun Z : Config d N => Z ∘ a) :=
      measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
    rw [show nB = e ∘ (fun Z : Config d N => Z ∘ a) from rfl,← Measure.map_map e.measurable ha]
    unfold prodLaw
    rw [pi_map_comp_of_injective (densMeas f) a.injective,pi_map_curry_eq]
  have hMarg (i : Fin n) : W.map (Function.eval i) = margLE k hk P := by
    have hE : Measurable (Function.eval i : (Fin n → Config d k) → Config d k) := measurable_pi_apply i
    unfold W
    rw [Measure.map_map hE hm]
    exact label_injection_map_eq_margLE hP hk
      ⟨fun j => a (i,j),fun j₁ j₂ he => congrArg Prod.snd (a.injective he)⟩
  change (n : ℝ≥0∞)*klDiv (margLE k hk P) (prodLaw f k) ≤ _
  refine (fixed_block_entropy_le W (prodLaw f k) (margLE k hk P) hMarg).trans ?_
  rw [← href]
  exact klDiv_map_le _ _ hm

end KineticRiesz.Impl.LaneH.SlowUltra
