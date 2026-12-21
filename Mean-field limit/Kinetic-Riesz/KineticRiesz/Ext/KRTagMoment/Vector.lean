module
public import KineticRiesz.Ext.KRTagMoment.Pair
public import KineticRiesz.Impl.LaneE.CriterionPathMoment
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {N d : ℕ} {G : E → E → E → Pos d} {p : ℝ}

def triple {F : Type*} (G : E → E → E → F) (w : E × E × E) := G w.1 w.2.1 w.2.2

def doubleSum (G : E → E → E → Pos d) (i : Fin N) (z : Fin N → E) : Pos d :=
  (Real.sqrt N * (((N:ℝ)-1)⁻¹)^2) • ∑ j ∈ Finset.univ.erase i,
    ∑ k ∈ (Finset.univ.erase i).filter (· ≠ j), G (z i) (z j) (z k)

theorem triple_second (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : (E × E) × E => (w.1.1,w.2,w.1.2))
      ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) := by
  have h1 := ((MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := μ) (ν := μ))).comp (measurePreserving_prodAssoc μ μ μ)
  convert h1 using 1
  funext w; rfl

theorem triple_last (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : (E × E) × E => (w.1.1,w.1.2,w.2))
      ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) := by
  convert measurePreserving_prodAssoc μ μ μ using 1
  funext w; rfl

theorem doubleSum_measurable (hG : AEStronglyMeasurable (triple G) (μ.prod (μ.prod μ)))
    (i : Fin N) :
    AEStronglyMeasurable (doubleSum G i) (Measure.pi fun _ => μ) := by
  unfold doubleSum
  refine AEStronglyMeasurable.const_smul (μ := Measure.pi fun _ : Fin N => μ) (f := fun z => ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).filter (· ≠ j), G (z i) (z j) (z k)) ?_ (Real.sqrt N * (((N:ℝ)-1)⁻¹)^2)
  refine Finset.aestronglyMeasurable_fun_sum _ fun j hj =>
    Finset.aestronglyMeasurable_fun_sum _ fun k hk => ?_
  obtain ⟨hk,hkj⟩ := Finset.mem_filter.mp hk
  exact hG.comp_measurePreserving (measurePreserving_triple μ
    (Finset.mem_erase.mp hj).1.symm (Finset.mem_erase.mp hk).1.symm hkj.symm)

theorem doubleSum_eLpNorm (N : ℕ) (hN : 2 ≤ N)
    (hG : Integrable (triple G) (μ.prod (μ.prod μ)))
    (hc2 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0)
    (hc3 : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0)
    (i : Fin N) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (doubleSum G i) (ENNReal.ofReal p) (Measure.pi fun _ => μ) ≤
      d * (ENNReal.ofReal (64 * (N : ℝ) ^ (2 / p - 3 / 2)) *
        eLpNorm (triple G) (ENNReal.ofReal p) (μ.prod (μ.prod μ))) := by
  let P := Measure.pi fun _ : Fin N => μ
  let pr : Fin d → (Pos d →L[ℝ] ℝ) := fun c => EuclideanSpace.proj c
  let X (c : Fin d) (z : Fin N → E) := ‖pr c (doubleSum G i z)‖
  let Γ := ENNReal.ofReal (64 * (N : ℝ) ^ (2 / p - 3 / 2)) *
        eLpNorm (triple G) (ENNReal.ofReal p) (μ.prod (μ.prod μ))
  have hm := doubleSum_measurable hG.aestronglyMeasurable i
  have hle (z : Fin N → E) : ‖doubleSum G i z‖ ≤ ‖(∑ c, X c) z‖ := by
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun c _ => norm_nonneg _)]
    exact norm_le_sum_coord _
  have hpc (c : Fin d) : eLpNorm (X c) (ENNReal.ofReal p) P ≤ Γ := by
    let g (x y z : E) := pr c (G x y z)
    have hs2 : ∀ᵐ q ∂(μ.prod μ), ∫ z, g q.1 z q.2 ∂μ = 0 := by
      filter_upwards [hc2, ((triple_second μ).integrable_comp_of_integrable hG).prod_right_ae]
        with q hq hi
      change Integrable (fun z => G q.1 z q.2) μ at hi
      unfold g
      rw [(pr c).integral_comp_comm hi,hq,map_zero]
    have hs3 : ∀ᵐ q ∂(μ.prod μ), ∫ z, g q.1 q.2 z ∂μ = 0 := by
      filter_upwards [hc3, ((triple_last μ).integrable_comp_of_integrable hG).prod_right_ae]
        with q hq hi
      change Integrable (fun z => G q.1 q.2 z) μ at hi
      unfold g
      rw [(pr c).integral_comp_comm hi,hq,map_zero]
    have hg : Integrable (triple g) (μ.prod (μ.prod μ)) := (pr c).integrable_comp hG
    have hX : X c = fun z => ‖distinctResidual g i z‖ := by
      funext z; simp only [X, doubleSum, map_smul, map_sum, smul_eq_mul, distinctResidual, g]
    have hmeas : AEStronglyMeasurable (distinctResidual g i) P := by
      have he : distinctResidual g i = (pr c) ∘ doubleSum G i := by
        funext z; simp only [Function.comp_apply, doubleSum, map_smul, map_sum, smul_eq_mul,
          distinctResidual, g]
      rw [he]
      exact (pr c).continuous.comp_aestronglyMeasurable hm
    rw [hX,eLpNorm_norm _ hmeas]
    refine (distinctResidual_eLpNorm N hN hg hs2 hs3 i hp1 hp2).trans ?_
    exact mul_le_mul_right (eLpNorm_mono hg.aestronglyMeasurable fun q =>
      norm_proj_le (triple G q) c) _
  have hpE : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  refine (eLpNorm_mono hm hle).trans ((eLpNorm_sum_le hpE).trans ?_)
  refine (Finset.sum_le_sum (fun c _ => hpc c)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms doubleSum_eLpNorm
end KineticRiesz.Pro.Tagged
