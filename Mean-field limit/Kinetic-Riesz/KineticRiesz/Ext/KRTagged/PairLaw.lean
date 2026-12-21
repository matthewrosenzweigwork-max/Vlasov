module
public import KineticRiesz.Ext.KRTagged.Indep
public import KineticRiesz.Ext.KRField.Path

/-! Joint convergence of k initial labels with a weakly converging
permutation-invariant statistic under the frozen product law. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Fluct

variable {X Ω : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tight_of_weak {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    {μ : ∀ n, Measure (A n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Y : ∀ n, A n → X} {W : Ω → X}
    (h : TendstoInDistribution Y atTop W μ P) :
    IsTightMeasureSet (range (fun n => (μ n).map (Y n))) := by
  have ht := isTightMeasureSet_of_isCompact_closure
    (h.tendsto.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  obtain ⟨A,hA,hA'⟩ := ht ε hε
  refine ⟨A,hA,?_⟩
  rintro _ ⟨n,rfl⟩
  exact hA' _ ⟨_, mem_range_self n,rfl⟩

variable {d k : ℕ} {f₀ : Phase d → ℝ}
    {Y : ∀ n, Config d (k+n) → X} {W : Ω → X}

def labels (k n : ℕ) (x : Config d (k+n)) : Config d k := fun i => x (Fin.castAdd n i)

theorem labels_measurable (n : ℕ) : Measurable (labels (d := d) k n) := by
  unfold labels; fun_prop

theorem labels_map (hf : IsProbDensity f₀) (k n : ℕ) :
    (prodLaw f₀ (k+n)).map (labels k n) = prodLaw f₀ k := by
  haveI := LaneE.densMeas_isProbabilityMeasure hf
  exact pi_map_comp_injective (densMeas f₀) (e := Fin.castAdd n)
    (fun _ _ h => Fin.ext (congrArg (Fin.val (n := k+n)) h))

theorem tight_pair (hf : IsProbDensity f₀)
    (hm : ∀ n, Measurable (Y n))
    (ht : IsTightMeasureSet (range (fun n => (prodLaw f₀ (k+n)).map (Y n)))) :
    IsTightMeasureSet (range (fun n =>
      (prodLaw f₀ (k+n)).map (fun x => (labels k n x,Y n x)))) := by
  haveI := LaneE.prodLaw_isProbabilityMeasure hf k
  have hs : IsTightMeasureSet {prodLaw f₀ k} := isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht hs ⊢
  intro ε hε
  obtain ⟨A,hA,hA'⟩ := hs (ε/2) (ENNReal.half_pos hε.ne')
  obtain ⟨B,hB,hB'⟩ := ht (ε/2) (ENNReal.half_pos hε.ne')
  refine ⟨A ×ˢ B,hA.prod hB,?_⟩
  rintro μ ⟨n,rfl⟩
  rw [Measure.map_apply ((labels_measurable n).prodMk (hm n)) (hA.prod hB).measurableSet.compl]
  have h1 := hA' _ (mem_singleton (prodLaw f₀ k))
  rw [← labels_map hf k n,Measure.map_apply (labels_measurable n) hA.measurableSet.compl] at h1
  have h2 := hB' _ (mem_range_self n)
  rw [Measure.map_apply (hm n) hB.measurableSet.compl] at h2
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε)))
  intro x hx
  exact not_and_or.mp hx

theorem joint_pair (hf : IsProbDensity f₀)
    (hm : ∀ n, Measurable (Y n))
    (hs : ∀ n x (σ : Equiv.Perm (Fin (k+n))), Y n (x ∘ σ) = Y n x)
    (h : letI := fun n => LaneE.prodLaw_isProbabilityMeasure hf (k+n)
      TendstoInDistribution Y atTop W (fun n => prodLaw f₀ (k+n)) P) :
    letI := fun n => LaneE.prodLaw_isProbabilityMeasure hf (k+n)
    letI := LaneE.prodLaw_isProbabilityMeasure hf k
    letI := h.aemeasurable_limit
    TendstoInDistribution (fun n x => (labels k n x,Y n x)) atTop id
      (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod (P.map W)) := by
  haveI := fun n => LaneE.prodLaw_isProbabilityMeasure hf (k+n)
  haveI := LaneE.prodLaw_isProbabilityMeasure hf k
  haveI := h.aemeasurable_limit
  have hu {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
      (μ : Measure (Config d k × X)) [IsProbabilityMeasure μ]
      (hμ : TendstoInDistribution (fun n x => (labels k n x,Y n x)) l id
        (fun n => prodLaw f₀ (k+n)) μ) :
      μ = (prodLaw f₀ k).prod (P.map W) := by
    have hi := indep_of_symmetric hf (Z := Prod.fst) (W := Prod.snd) hm hs hl hμ
    have he := (indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mp hi.symm
    have hL : TendstoInDistribution (fun n => labels k n) l id
        (fun n => prodLaw f₀ (k+n)) (prodLaw f₀ k) := by
      refine ⟨fun n => (labels_measurable n).aemeasurable,aemeasurable_id,?_⟩
      apply tendsto_const_nhds.congr
      intro n
      exact Subtype.ext (Measure.map_id.trans (labels_map hf k n).symm)
    have h1 := tendstoInDistribution_unique _ (hμ.continuous_comp continuous_fst) hL
    have hW : TendstoInDistribution Y l W (fun n => prodLaw f₀ (k+n)) P :=
      ⟨fun n => (hm n).aemeasurable,h.aemeasurable_limit,h.tendsto.mono_left hl⟩
    have h2 := tendstoInDistribution_unique _ (hμ.continuous_comp continuous_snd) hW
    change μ.map id = (μ.map Prod.fst).prod (μ.map Prod.snd) at he
    change μ.map Prod.fst = (prodLaw f₀ k).map id at h1
    change μ.map Prod.snd = P.map W at h2
    rwa [Measure.map_id,h1,h2,Measure.map_id] at he
  obtain ⟨μ,hμ,hconv⟩ := path_limit_of_tight_unique
    (fun n => ((labels_measurable n).prodMk (hm n)).aemeasurable)
    (tight_pair hf hm (tight_of_weak h))
    (fun hl hr μ ν _ _ hμ hν => (hu hl μ hμ).trans (hu hr ν hν).symm)
  have he := hu le_rfl μ hconv
  subst μ
  exact hconv

#print axioms joint_pair
end KineticRiesz.Pro.Tagged
