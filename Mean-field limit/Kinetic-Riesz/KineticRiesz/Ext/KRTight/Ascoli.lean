module
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

set_option autoImplicit false
@[expose] public section
noncomputable section
open Metric Topology Set Filter
namespace KineticRiesz.Pro.Fluct
variable {I E : Type} [MetricSpace I] [MetricSpace E] [CompleteSpace E]

/-- The compactness step only needs control of the values at countably many dense times. -/
theorem compact_holder_constraints {t : ℕ → I} (ht : DenseRange t)
    (L : ℕ → Set E) (hL : ∀ i, IsCompact (L i)) {γ : ℝ} (hγ : 0 < γ) (M : ℝ) :
    IsCompact {f : C(I,E) | (∀ i, f (t i) ∈ L i) ∧
      ∀ x y, dist (f x) (f y) ^ 2 ≤ M * dist x y ^ γ} := by
  let A := {f : I → E | (∀ i, f (t i) ∈ L i) ∧
      ∀ x y, dist (f x) (f y) ^ 2 ≤ M * dist x y ^ γ}
  have hc : IsClosed A := by
    simp only [A,ofPred_and,ofPred_forall]
    refine (isClosed_iInter fun i => (hL i).isClosed.preimage (continuous_apply (t i))).inter ?_
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (((continuous_apply x).dist (continuous_apply y)).pow 2) continuous_const
  have hu : UniformEquicontinuous ((↑) : A → I → E) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    have he : Tendsto (fun r : ℝ => M * r ^ γ) (𝓝 0) (𝓝 0) := by
      have hh : Continuous (fun r : ℝ => M * r ^ γ) :=
        continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hγ.le))
      simpa only [Real.zero_rpow hγ.ne', mul_zero] using hh.tendsto 0
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (he (gt_mem_nhds (by positivity : 0 < ε ^ 2)))
    refine ⟨δ,hδ,fun x y hxy f => ?_⟩
    have hv : M * dist x y ^ γ < ε ^ 2 :=
      hδ' (show dist x y ∈ ball (0:ℝ) δ by simpa [mem_ball,Real.dist_eq] using hxy)
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp ((f.2.2 x y).trans_lt hv)
  have hb (x : I) : TotallyBounded ((fun f : I → E => f x) '' A) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformEquicontinuous_iff.mp hu _ (half_pos hε)
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp ht x δ hδ
    obtain ⟨s,hs,hs'⟩ := Metric.totallyBounded_iff.mp (hL k).totallyBounded _ (half_pos hε)
    refine ⟨s,hs,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hs' (hf.1 k))
    refine mem_iUnion₂.mpr ⟨z,hz,mem_ball.mpr ?_⟩
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hδ' x (t k) hk ⟨f,hf⟩)
      (mem_ball.mp hyz)).trans_eq (add_halves ε))
  have hA : IsCompact A :=
    (isCompact_pi_infinite fun x => (hb x).closure.isCompact_of_isClosed isClosed_closure)
      |>.of_isClosed_subset hc (fun f hf x => subset_closure ⟨f,hf,rfl⟩)
  let S := {f : C(I,E) | (f : I → E) ∈ A}
  have he : ContinuousMap.toFun '' S = A := by
    ext f
    refine ⟨?_,fun hf => ⟨⟨f,hu.equicontinuous.continuous ⟨f,hf⟩⟩,hf,rfl⟩⟩
    rintro ⟨g,hg,rfl⟩
    exact hg
  exact ArzelaAscoli.isCompact_of_equicontinuous S (he.symm ▸ hA)
    ((hu.comp (fun g : S => (⟨g.val,g.2⟩ : A))).equicontinuous)

#print axioms compact_holder_constraints
end KineticRiesz.Pro.Fluct
