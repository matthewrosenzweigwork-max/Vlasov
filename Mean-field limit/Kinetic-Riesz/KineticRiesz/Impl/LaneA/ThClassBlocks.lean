module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# th:class TC-21 core, author A: the block entropy inequality eq:blocks (l.4914-4928)

For an exchangeable law `P` of `n` variables and `k ≤ n`:
`⌊n/k⌋ · KL(P_k | f^{⊗k}) ≤ KL(P | f^{⊗n})`.
Route as in the source: keep `b k` variables, split off one block at a time with the KL chain rule (Mathlib
`klDiv_compProd_eq_add`) plus data processing (`klDiv_map_le`), and use symmetry for the law of each block.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Superadditivity of KL with respect to a product reference measure. -/
theorem klDiv_fst_add_snd_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] (ρ : Measure (β × γ)) [IsProbabilityMeasure ρ]
    (μ : Measure β) (ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv ρ.fst μ + klDiv ρ.snd ν ≤ klDiv ρ (μ.prod ν) := by
  have h1 : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
  have h2 : μ ⊗ₘ Kernel.const β ν = μ.prod ν := Measure.compProd_const
  have hchain := klDiv_compProd_eq_add ρ.fst μ ρ.condKernel (Kernel.const β ν)
  rw [h1, h2] at hchain
  rw [hchain]
  gcongr
  have hm := klDiv_map_le ρ (ρ.fst.prod ν) measurable_snd
  rw [Measure.compProd_const]
  have e1 : ρ.map Prod.snd = ρ.snd := rfl
  have e2 : (ρ.fst.prod ν).map Prod.snd = ν := Measure.snd_prod
  rw [e1, e2] at hm
  exact hm

variable {α : Type*} [MeasurableSpace α]

/-- KL is invariant under a measurable equivalence. -/
theorem klDiv_map_equiv {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (e : β ≃ᵐ γ)
    (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable
    e.measurable, e.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- The law of the coordinates `g`. -/
noncomputable abbrev lawOf {n : ℕ} {ι : Type*} (P : Measure (Fin n → α)) (g : ι → Fin n) :
    Measure (ι → α) :=
  P.map fun Z => Z ∘ g

theorem measurable_comp_right {ι ι' : Type*} (g : ι' → ι) :
    Measurable fun Z : ι → α => Z ∘ g :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (g i)

/-- The product measure restricted to an injective family of coordinates is again the product measure. -/
theorem pi_map_comp_of_injective {ι ι' : Type*} [Fintype ι] [Fintype ι'] (f : Measure α)
    [IsProbabilityMeasure f] {g : ι' → ι} (hg : Function.Injective g) :
    (Measure.pi fun _ : ι => f).map (fun Z => Z ∘ g) = Measure.pi fun _ : ι' => f := by
  classical
  refine (Measure.pi_eq (μ := fun _ : ι' => f) fun s hs => ?_).symm
  set s' : ι → Set α := fun j => ⋂ i ∈ {i | g i = j}, s i with hs'def
  have hpre : (fun Z : ι → α => Z ∘ g) ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply, hs'def, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro h j i rfl; exact h i
    · intro h i; exact h (g i) i rfl
  rw [Measure.map_apply (measurable_comp_right g) (MeasurableSet.univ_pi hs), hpre,
    Measure.pi_pi]
  have hon : ∀ i, s' (g i) = s i := by
    intro i
    ext x
    simp only [hs'def, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h; exact h i rfl
    · intro h i' hi'; rwa [hg hi']
  have hoff : ∀ j, j ∉ Set.range g → s' j = Set.univ := by
    intro j hj
    ext x
    simp only [hs'def, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i hi; exact absurd ⟨i, hi⟩ hj
  symm
  refine Fintype.prod_of_injective g hg _ _ (fun j hj => by rw [hoff j hj, measure_univ]) ?_
  intro i; rw [hon]

/-- Exchangeability gives the same law for any two injective families of coordinates. -/
theorem lawOf_eq {n : ℕ} {ι : Type*} [Finite ι] (P : Measure (Fin n → α))
    (hP : ∀ σ : Equiv.Perm (Fin n), P.map (fun Z => Z ∘ σ) = P) {g g' : ι → Fin n}
    (hg : Function.Injective g) (hg' : Function.Injective g') : lawOf P g' = lawOf P g := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair g g' hg hg'
  have hcomp : (fun Z : Fin n → α => Z ∘ g') = (fun Z => Z ∘ g) ∘ (fun Z => Z ∘ σ) := by
    funext Z; funext i; simp [hσ]
  rw [lawOf, hcomp, ← Measure.map_map (measurable_comp_right g) (measurable_comp_right _), hP σ]

theorem isProb_lawOf {n : ℕ} {ι : Type*} (P : Measure (Fin n → α)) [IsProbabilityMeasure P]
    (g : ι → Fin n) : IsProbabilityMeasure (lawOf P g) :=
  inferInstance

/-- Reindexing by an equivalence does not change the KL divergence to the product measure. -/
theorem klDiv_lawOf_comp_equiv {n : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (P : Measure (Fin n → α)) [IsProbabilityMeasure P] (f : Measure α) [IsProbabilityMeasure f]
    (g : ι → Fin n) (σ : ι' ≃ ι) :
    klDiv (lawOf P (g ∘ σ)) (Measure.pi fun _ => f) = klDiv (lawOf P g) (Measure.pi fun _ => f) := by
  have := isProb_lawOf P g
  have := isProb_lawOf P (g ∘ σ)
  have e1 : lawOf P (g ∘ σ) = (lawOf P g).map (fun W => W ∘ ⇑σ) := by
    rw [lawOf, lawOf, Measure.map_map (measurable_comp_right _) (measurable_comp_right _)]; rfl
  have e2 : lawOf P g = (lawOf P (g ∘ σ)).map (fun W => W ∘ ⇑σ.symm) := by
    rw [e1, Measure.map_map (measurable_comp_right _) (measurable_comp_right _)]
    have : ((fun W : ι' → α => W ∘ ⇑σ.symm) ∘ fun W : ι → α => W ∘ ⇑σ) = id := by
      funext W i; simp
    rw [this, Measure.map_id]
  have p1 := pi_map_comp_of_injective (ι := ι) f σ.injective
  have p2 := pi_map_comp_of_injective (ι := ι') f σ.symm.injective
  refine le_antisymm ?_ ?_
  · have h := klDiv_map_le (lawOf P g) (Measure.pi fun _ : ι => f) (measurable_comp_right σ)
    rwa [← e1, p1] at h
  · have h := klDiv_map_le (lawOf P (g ∘ σ)) (Measure.pi fun _ : ι' => f)
      (measurable_comp_right σ.symm)
    rwa [← e2, p2] at h

/-- Splitting off a block: superadditivity for coordinates indexed by a sum type. -/
theorem klDiv_lawOf_sum_le {n : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [StandardBorelSpace α] [Nonempty α]
    (P : Measure (Fin n → α)) [IsProbabilityMeasure P] (f : Measure α) [IsProbabilityMeasure f]
    (g : ι₁ ⊕ ι₂ → Fin n) :
    klDiv (lawOf P (g ∘ Sum.inl)) (Measure.pi fun _ => f) +
        klDiv (lawOf P (g ∘ Sum.inr)) (Measure.pi fun _ => f) ≤
      klDiv (lawOf P g) (Measure.pi fun _ => f) := by
  have := isProb_lawOf P g
  set e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => α)
  have hpi : (Measure.pi fun _ : ι₁ ⊕ ι₂ => f).map e =
      (Measure.pi fun _ : ι₁ => f).prod (Measure.pi fun _ : ι₂ => f) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => f)).map_eq
  have : IsProbabilityMeasure ((lawOf P g).map e) :=
    inferInstance
  have hfst : ((lawOf P g).map e).fst = lawOf P (g ∘ Sum.inl) := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable, lawOf, lawOf,
      Measure.map_map (measurable_fst.comp e.measurable) (measurable_comp_right _)]
    rfl
  have hsnd : ((lawOf P g).map e).snd = lawOf P (g ∘ Sum.inr) := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable, lawOf, lawOf,
      Measure.map_map (measurable_snd.comp e.measurable) (measurable_comp_right _)]
    rfl
  have h := klDiv_fst_add_snd_le ((lawOf P g).map e) (Measure.pi fun _ : ι₁ => f)
    (Measure.pi fun _ : ι₂ => f)
  rw [hfst, hsnd, ← hpi, klDiv_map_equiv] at h
  exact h

/-- The block equivalence `Fin (m+1) × Fin k ≃ (Fin m × Fin k) ⊕ Fin k`. -/
noncomputable def blockSplit (m k : ℕ) : Fin (m + 1) × Fin k ≃ (Fin m × Fin k) ⊕ Fin k :=
  ((finSuccEquivLast.trans (Equiv.optionEquivSumPUnit.{0} (Fin m))).prodCongr (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd _)))

/-- **eq:blocks** (l.4914-4928): for an exchangeable law `P` of `n` variables and `k ≤ n`,
`⌊n/k⌋ KL(P_k | f^{⊗k}) ≤ KL(P | f^{⊗n})`. -/
theorem nat_div_mul_klDiv_marg_le [StandardBorelSpace α] [Nonempty α] {n k : ℕ} (hk : k ≤ n)
    (P : Measure (Fin n → α)) [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm (Fin n), P.map (fun Z => Z ∘ σ) = P) (f : Measure α)
    [IsProbabilityMeasure f] :
    ((n / k : ℕ) : ℝ≥0∞) *
        klDiv (P.map fun Z (i : Fin k) => Z (Fin.castLE hk i)) (Measure.pi fun _ => f) ≤
      klDiv P (Measure.pi fun _ => f) := by
  set K := klDiv (lawOf P (Fin.castLE hk)) (Measure.pi fun _ : Fin k => f) with hK
  have claim : ∀ m : ℕ, ∀ g : Fin m × Fin k → Fin n, Function.Injective g →
      (m : ℝ≥0∞) * K ≤ klDiv (lawOf P g) (Measure.pi fun _ => f) := by
    intro m
    induction m with
    | zero => intro g _; simp
    | succ m ih =>
      intro g hg
      have hg' : Function.Injective (g ∘ (blockSplit m k).symm) := hg.comp (Equiv.injective _)
      rw [← klDiv_lawOf_comp_equiv P f g (blockSplit m k).symm]
      refine le_trans ?_ (klDiv_lawOf_sum_le P f (g ∘ (blockSplit m k).symm))
      have h1 := ih _ (hg'.comp Sum.inl_injective)
      have h2 : lawOf P ((g ∘ (blockSplit m k).symm) ∘ Sum.inr) = lawOf P (Fin.castLE hk) :=
        lawOf_eq P hP (Fin.castLE_injective hk) (hg'.comp Sum.inr_injective)
      rw [h2, ← hK]
      push_cast
      rw [add_mul, one_mul]
      gcongr
  have hbk : n / k * k ≤ n := Nat.div_mul_le_self n k
  set g : Fin (n / k) × Fin k → Fin n := Fin.castLE hbk ∘ finProdFinEquiv with hgdef
  have hg : Function.Injective g := (Fin.castLE_injective hbk).comp finProdFinEquiv.injective
  have h1 := claim (n / k) g hg
  have h2 := klDiv_map_le P (Measure.pi fun _ : Fin n => f) (measurable_comp_right g)
  rw [pi_map_comp_of_injective f hg] at h2
  exact (h1.trans h2)

end KineticRiesz.Impl.LaneA.ThClass
