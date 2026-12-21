module
public import KineticRiesz.Pro.MainCExpansion
public import KineticRiesz.Pro.MainCProjLp

/-! Two successive contractions in the third-label term cost at
most four in Lᵖ, uniformly up to p=1. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

variable {t p : ℝ} {ν : ℝ → Measure (Phase d)} [IsProbabilityMeasure (ν t)]

theorem H_remove_middle
    (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (hd : ∀ᵐ p ∂(ν t).prod (ν t), ∀ v w : Phase d,
      Integrable (fun x => spatial U t (x,p.2) (0,w)) (ν t) ∧
      Integrable (fun y => spatial U t (p.1,y) (v,0)) (ν t) ∧
      spatial (project ν U) t p (v,w) =
        spatial U t p (v,w) -
          (∫ x, spatial U t (x,p.2) (0,w) ∂ν t) -
          (∫ y, spatial U t (p.1,y) (v,0) ∂ν t)) :
    ∀ᵐ q ∂(ν t).prod (ν t), ∀ z, H K f (project ν U) t q.1 q.2 z =
      H K f U t q.1 q.2 z - ∫ y, H K f U t q.1 y z ∂ν t := by
  filter_upwards [hd, ae_swap_of_ae hd] with q h h'
  intro z
  let v := kick K (f t) q.1 z
  have h1 := (h v 0).2.2
  have h2 := (h' 0 v).2.2
  have e0 (r) : spatial U t r (0,0) = 0 := map_zero (fderiv ℝ U (t,r))
  have hA := (h v 0).2.1
  have hB : Integrable (fun x => spatial U t (x,q.1) (0,v)) (ν t) := (h' 0 v).1
  unfold H
  change spatial (project ν U) t q (v,0) + spatial (project ν U) t q.swap (0,v) =
    spatial U t q (v,0) + spatial U t q.swap (0,v) -
      ∫ y, spatial U t (q.1,y) (v,0) + spatial U t (y,q.1) (0,v) ∂ν t
  rw [h1,h2,integral_add hA hB]
  simp only [e0,integral_zero,sub_zero,Prod.fst_swap,Prod.snd_swap]
  ring

theorem mp12 (μ : Measure (Phase d)) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : Phase d × Phase d × Phase d => (q.2.1,q.1,q.2.2))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  (measurePreserving_prodAssoc μ μ μ).comp
    (((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id μ)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ μ)))

noncomputable def threeLp (μ : Measure (Phase d)) (p : ℝ)
    (G : Phase d → Phase d → Phase d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun q : Phase d × Phase d × Phase d => G q.1 q.2.1 q.2.2) (ENNReal.ofReal p)
    (μ.prod (μ.prod μ))

theorem remove_middle_cost {μ : Measure (Phase d)} [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    {A B : Phase d → Phase d → Phase d → ℝ}
    (ha : Measurable fun q : Phase d × Phase d × Phase d => A q.1 q.2.1 q.2.2)
    (hb : Measurable fun q : Phase d × Phase d × Phase d => B q.1 q.2.1 q.2.2)
    (he : ∀ᵐ q ∂μ.prod μ, ∀ z, B q.1 q.2 z = A q.1 q.2 z - ∫ y, A q.1 y z ∂μ) :
    threeLp μ p (remainder μ B) ≤ 4 * threeLp μ p A := by
  have hm := mp12 μ
  have h1 : threeLp μ p (remainder μ B) ≤ 2 * threeLp μ p B := eLpNorm_sub_average hp hb
  have h2 : threeLp μ p B ≤ 2 * threeLp μ p A := by
    unfold threeLp
    rw [← eLpNorm_comp_measurePreserving hb.aestronglyMeasurable hm,
      ← eLpNorm_comp_measurePreserving ha.aestronglyMeasurable hm]
    let S := fun q : Phase d × Phase d × Phase d => A q.2.1 q.1 q.2.2
    have hs : Measurable S := ha.comp hm.measurable
    have h3 := eLpNorm_sub_average (μ := μ) (ν := μ.prod μ) hp hs
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h3
    have ham := (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ μ)).comp hm
    filter_upwards [ham.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae he)]
      with q hq
    exact hq q.2.2
  refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [← mul_assoc]
  norm_num

#print axioms H_remove_middle
#print axioms remove_middle_cost
end KineticRiesz.Pro.MainC
