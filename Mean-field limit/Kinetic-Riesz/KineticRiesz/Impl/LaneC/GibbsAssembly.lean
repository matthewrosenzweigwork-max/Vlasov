module

public import KineticRiesz.Impl.LaneC.PairEliminate
public import KineticRiesz.Impl.LaneC.MutualTilt
public import KineticRiesz.Impl.LaneC.ChaosTransfer
public import KineticRiesz.Impl.LaneE.CriterionSymm

/-! Recover the entire dynamic conclusion of cor:contig from one static estimate.
All quantifiers on the time and limiting probability law are outside the estimates. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Contig
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.Elimination
open scoped ENNReal

variable {d N : ℕ} {s : ℝ} {f₀ : Phase d → ℝ}

theorem pairs_relabel {X : Type*} (A : X → X → ℝ) (hs : ∀ x y, A x y = A y x)
    (z : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    pairs A (z ∘ σ) = pairs A z := by
  have he := split_pairs (z ∘ σ) hs
  have hid : (∑ i, ∑ j, A (z (σ i)) (z (σ j))) = ∑ i, ∑ j, A (z i) (z j) := by
    simp_rw [fun i => Equiv.sum_comp σ (fun j => A (z (σ i)) (z j))]
    exact Equiv.sum_comp σ (fun i => ∑ j, A (z i) (z j))
  have hd : (∑ i, A (z (σ i)) (z (σ i))) = ∑ i, A (z i) (z i) :=
    Equiv.sum_comp σ (fun i => A (z i) (z i))
  simp only [Function.comp_apply] at he
  rw [hid,hd,split_pairs z hs] at he
  linarith

theorem modEnergy_relabel (s : ℝ) (f₀ : Phase d → ℝ) (Z : Config d N)
    (σ : Equiv.Perm (Fin N)) : modEnergy s f₀ (Z ∘ σ) = modEnergy s f₀ Z := by
  let A : Phase d → Phase d → ℝ := fun z w => rieszPotential s (z.1 - w.1)
  have hs : ∀ z w, A z w = A w z := by
    intro z w
    simp only [A, rieszPotential, norm_sub_rev z.1 w.1]
  change (N : ℝ)⁻¹ * pairs A (Z ∘ σ) - ∑ i, meanPot s f₀ (Z (σ i)).1 + _ =
    (N : ℝ)⁻¹ * pairs A Z - ∑ i, meanPot s f₀ (Z i).1 + _
  rw [pairs_relabel A hs Z σ, Equiv.sum_comp σ (fun i => meanPot s f₀ (Z i).1)]

theorem modGibbs_symm (s : ℝ) (hf : IsProbDensity f₀) (N : ℕ) (β : ℝ) :
    IsSymmetric (modGibbs s f₀ N β) := by
  intro σ
  let e : Config d N ≃ᵐ Config d N :=
    { toFun := fun z => z ∘ σ
      invFun := fun z => z ∘ σ.symm
      left_inv := fun z => by simp [Function.comp_assoc]
      right_inv := fun z => by simp [Function.comp_assoc]
      measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply (σ i)
      measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply (σ.symm i) }
  let f := fun z : Config d N => ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ z)) / partitionFn s f₀ N β
  have he : MeasurePreserving e (prodLaw f₀ N) (prodLaw f₀ N) :=
    ⟨e.measurable, KineticRiesz.LaneE.prodLaw_isSymmetric hf N σ⟩
  have hf' (z : Config d N) : f (e z) = f z := by
    change ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ (z ∘ σ))) / _ = _
    rw [modEnergy_relabel]
  change ((prodLaw f₀ N).withDensity f).map e = (prodLaw f₀ N).withDensity f
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (e.measurable hA), ← lintegral_indicator hA,
    ← he.lintegral_comp_emb e.measurableEmbedding (A.indicator f)]
  exact lintegral_congr fun z => by
    by_cases hz : e z ∈ A <;> simp [Set.indicator, hz, hf']

variable {β : ℕ → ℝ} {C K : ℝ}

theorem contig_of_control (hs : 0 ≤ s) (hf : IsProbDensity f₀)
    (h : ∀ N, Tilt.Control (prodLaw f₀ N)
      (fun Z => -β N * modEnergy s f₀ Z) C K) :
    (ContiguousTo (fun N => modGibbs s f₀ N (β N)) (prodLaw f₀) ∧
      ContiguousTo (prodLaw f₀) (fun N => modGibbs s f₀ N (β N))) ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (∀ N : ℕ,
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩) (prodLaw f₀ N) ∧
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩)
          (modGibbs s f₀ N (β N))) ∧
      ∀ μ : Measure (Phase d), IsProbabilityMeasure μ →
      (IsChaoticM (fun N => lawAt (odeField s 1) t (prodLaw f₀ N) ⟨t, ht, le_rfl⟩) μ ↔
       IsChaoticM (fun N => lawAt (odeField s 1) t (modGibbs s f₀ N (β N)) ⟨t, ht, le_rfl⟩) μ) := by
  obtain ⟨H,hm⟩ := Tilt.gibbs_pair hs hf h
  refine ⟨H,fun t ht => ⟨hm t ht, fun μ hμ => ?_⟩⟩
  let : ∀ n, IsProbabilityMeasure (prodLaw f₀ n) := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf
  let : IsProbabilityMeasure μ := hμ
  have hgp (n : ℕ) : IsProbabilityMeasure (modGibbs s f₀ n (β n)) := (h n).prob
  have hprob (n : ℕ) (Q : Measure (Config d n)) (hq : IsProbabilityMeasure Q) :
      IsProbabilityMeasure (lawAt (odeField s 1) t Q ⟨t,ht,le_rfl⟩) :=
    (Measure.isProbabilityMeasure_map_iff (Tilt.ode_eval hs ht n).aemeasurable).mpr hq
  have hsym (n : ℕ) (Q : Measure (Config d n)) (hq : IsSymmetric Q) :
      IsSymmetric (lawAt (odeField s 1) t Q ⟨t,ht,le_rfl⟩) :=
    lawAt_isSymmetric (pairField_equivariant ((1 : ℝ) / n) (rieszForce s))
      t hq ⟨t,ht,le_rfl⟩ (Tilt.ode_eval hs ht n).aemeasurable
  have P := fun n => hprob n (prodLaw f₀ n) (KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf n)
  have Q := fun n => hprob n _ (hgp n)
  have S := fun n => hsym n _ (KineticRiesz.LaneE.prodLaw_isSymmetric hf n)
  have R := fun n => hsym n _ (modGibbs_symm s hf n (β n))
  exact ⟨Chaos.transfer P Q S R (Tilt.ode_contiguous H.1 hs ht),
    Chaos.transfer Q P R S (Tilt.ode_contiguous H.2 hs ht)⟩

end KineticRiesz.Impl.LaneC.Contig
