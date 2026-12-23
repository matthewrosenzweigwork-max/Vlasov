module
public import KineticRiesz.Impl.LaneH.SlowUltra.BlockEndpoint

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz InformationTheory
open scoped ENNReal BoundedContinuousFunction
variable {d N k : ℕ}

theorem symmetric_map_eval_eq {P : Measure (Config d N)} (hP : IsSymmetric P) (i j : Fin N) :
    P.map (Function.eval i) = P.map (Function.eval j) := by
  let σ := Equiv.swap i j
  have hσm : Measurable (fun Z : Config d N => Z ∘ σ) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  conv_lhs => rw [← hP σ,Measure.map_map (measurable_pi_apply i) hσm]
  congr 1
  funext Z
  exact congrArg Z (Equiv.swap_apply_left i j)

/-- Arbitrary finitely many unused indices are filled with the fixed target;
every large-N evaluation is the actual first k labels of the same law. -/
def fixedBlockLaw {k : ℕ} (f : Phase d → ℝ) (P : (N : ℕ) → Measure (Config d N))
    (N : ℕ) : Measure (Config d k) :=
  if h : k ≤ N then margLE k h (P N) else prodLaw f k

theorem fixedBlockLaw_probability {k : ℕ} {f : Phase d → ℝ} (hf : IsProbDensity f)
    (P : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (P N)] (N : ℕ) :
    IsProbabilityMeasure (fixedBlockLaw (k:=k) f P N) := by
  unfold fixedBlockLaw
  split
  · unfold margLE
    infer_instance
  · exact LaneE.prodLaw_isProbabilityMeasure hf k

/-- One-label convergence plus the actual specific entropy limit implies the
required limiting law for every block of the original configurations. -/
theorem fixedBlockLaw_tendsto_of_specificEntropy (hk : 0 < k)
    {f g : Phase d → ℝ} (hf : IsProbDensity f) (hg : IsProbDensity g)
    (P : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (P N)]
    (hPs : ∀ N, IsSymmetric (P N))
    (hG : klDiv (densMeas g) (densMeas f) ≠ ⊤)
    (hFirst : ∀ ψ : Phase d →ᵇ ℝ, Tendsto (fun N : ℕ =>
      if hn : 0 < N then ∫ z, ψ z ∂(P N).map (Function.eval ⟨0,hn⟩) else 0) atTop
      (𝓝 (∫ z, ψ z ∂densMeas g)))
    (hEnt : Tendsto (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * klDiv (P N) (prodLaw f N)) atTop
      (𝓝 (klDiv (densMeas g) (densMeas f)))) :
    ∀ ψ : Config d k →ᵇ ℝ,
    Tendsto (fun N => ∫ Z, ψ Z ∂fixedBlockLaw (k:=k) f P N) atTop (𝓝 (∫ Z, ψ Z ∂prodLaw g k)) := by
  let A (N : ℕ) : ProbabilityMeasure (Config d k) := ⟨fixedBlockLaw f P N,fixedBlockLaw_probability hf P N⟩
  let G : ProbabilityMeasure (Phase d) := ⟨densMeas g,LaneE.densMeas_isProbabilityMeasure hg⟩
  let F : ProbabilityMeasure (Phase d) := ⟨densMeas f,LaneE.densMeas_isProbabilityMeasure hf⟩
  have hPr : IsProbabilityMeasure (Measure.pi (fun _ : Fin k => (G : Measure (Phase d)))) :=
    LaneE.prodLaw_isProbabilityMeasure hg k
  have hEval (j : Fin k) : Tendsto (fun n => (A n).map (Function.eval j)) atTop (𝓝 G) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro ψ
    refine (hFirst ψ).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn' := hk.trans_le hn
    have hab : (A n : Measure (Config d k)) = margLE k hn (P n) := by
      change fixedBlockLaw (k:=k) f P n = _
      rw [fixedBlockLaw,dite_eq_left hn]
    rw [dite_eq_left hn',ProbabilityMeasure.toMeasure_map,hab]
    have hm : Measurable (fun (Z : Config d n) (i : Fin k) => Z (Fin.castLE hn i)) :=
      measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
    have he : (margLE k hn (P n)).map (Function.eval j) =
      (P n).map (Function.eval ⟨0,hn'⟩) := by
      unfold margLE
      rw [Measure.map_map (measurable_pi_apply j) hm]
      exact symmetric_map_eval_eq (hPs n) (Fin.castLE hn j) ⟨0,hn'⟩
    rw [he]
  have hT := fixed_block_tight_of_eval_tendsto A G hEval
  have hB (ε : ℝ≥0∞) (hε : 0 < ε) : ∀ᶠ n in atTop,
      klDiv (A n : Measure (Config d k)) (Measure.pi fun _ : Fin k => (F : Measure (Phase d))) ≤
        (k:ℝ≥0∞)*klDiv (G : Measure (Phase d)) (F : Measure (Phase d))+ε := by
    filter_upwards [eventually_ge_atTop k,block_entropy_eventually_le hPs hk hf hG hEnt hε] with n hn h
    change klDiv (fixedBlockLaw (k:=k) f P n) (prodLaw f k) ≤
      (k:ℝ≥0∞)*klDiv (densMeas g) (densMeas f)+ε
    rw [fixedBlockLaw,dite_eq_left hn]
    exact h hn
  have h := fixed_block_weak_of_sharp_entropy k A G F hG hT hEval hB
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h

end KineticRiesz.Impl.LaneH.SlowUltra
