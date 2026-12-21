module

public import KineticRiesz.Impl.LaneE.CriterionTV
public import KineticRiesz.LaneE.ProdLaw

/-! Independence of fixed labels from weak limits of symmetric statistics.
The finite-N argument adapts the block averaging step in
`KineticRiesz.Impl.LaneE.Criterion.etvDist_margLE_le_of_block`
to an arbitrary permutation-invariant event. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Impl.LaneE.Criterion

private theorem restricted_variance {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {B : X → ℝ} (hB : Measurable B)
    (hb : ∀ x, B x ∈ Icc (0:ℝ) 1) (c : ℝ) {E : Set X} (hE : MeasurableSet E) :
    (∫ x in E, B x ∂μ) - c * μ.real E ≤ Real.sqrt (∫ x, (B x - c)^2 ∂μ) := by
  let Y := fun x => B x - c
  let d := ∫ x in E, Y x ∂μ
  have hi : Integrable B μ := Integrable.of_bound hB.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hL : MemLp B 2 μ :=
    (memLp_const (1:ℝ)).mono' hB.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hY : MemLp Y 2 μ := hL.sub (memLp_const c)
  have hYi := hY.integrable (by norm_num)
  have hY2 := hY.integrable_sq
  have hleft : (∫ x in E, B x ∂μ) - c * μ.real E = d := by
    dsimp [d,Y]
    rw [integral_sub hi.integrableOn (integrable_const _), setIntegral_const,smul_eq_mul,mul_comm c]
  have hD : d^2 ≤ ∫ x, Y x ^ 2 ∂μ := by
    have hpt (x : X) : 2*d * (E.indicator Y x) ≤ Y x ^ 2 + d ^ 2 := by
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]; nlinarith [sq_nonneg (Y x - d)]
      · rw [indicator_of_notMem hx, mul_zero]; positivity
    have h := integral_mono ((hYi.indicator hE).const_mul (2*d))
      (hY2.add (integrable_const (d^2))) hpt
    simp only [integral_const_mul, integral_indicator hE, Pi.add_apply, integral_add hY2 (integrable_const _),
      integral_const, probReal_univ, one_smul] at h
    change 2*d*d ≤ _ at h
    linarith
  rw [hleft]
  exact (le_abs_self d).trans ((Real.sqrt_sq_eq_abs d).symm.trans_le (Real.sqrt_le_sqrt hD))

variable {d k N : ℕ} {ρ : Phase d → ℝ}

private theorem restrict_symmetric {μ : Measure (Config d N)} (hμ : IsSymmetric μ)
    {E : Set (Config d N)} (hE : MeasurableSet E)
    (he : ∀ σ : Equiv.Perm (Fin N), (fun Z => Z ∘ σ) ⁻¹' E = E) :
    IsSymmetric (μ.restrict E) := by
  intro σ
  have hm : Measurable (fun Z : Config d N => Z ∘ σ) := by fun_prop
  have h := Measure.restrict_map (μ := μ) hm hE
  rw [hμ σ, he σ] at h
  exact h.symm

theorem event_bound (hf : IsProbDensity ρ) (hk : k ≤ N) (hL : 0 < N / k)
    {S : Set (Config d k)} (hS : MeasurableSet S) {E : Set (Config d N)}
    (hE : MeasurableSet E) (he : ∀ σ : Equiv.Perm (Fin N), (fun Z => Z ∘ σ) ⁻¹' E = E) :
    prodLaw ρ N ((fun Z i => Z (Fin.castLE hk i)) ⁻¹' S ∩ E) ≤
      prodLaw ρ k S * prodLaw ρ N E + ENNReal.ofReal (Real.sqrt (((N/k : ℕ):ℝ)⁻¹)) := by
  haveI := LaneE.densMeas_isProbabilityMeasure hf
  haveI := LaneE.prodLaw_isProbabilityMeasure hf N
  haveI := LaneE.prodLaw_isProbabilityMeasure hf k
  let μ := (prodLaw ρ N).restrict E
  have hμ : IsSymmetric μ := restrict_symmetric (LaneE.prodLaw_isSymmetric hf N) hE he
  have hL' : 0 < ((N/k : ℕ):ℝ) := by exact_mod_cast hL
  have hm : (∫ Z, blockAvg S Z ∂μ) = (margLE k hk μ).real S := by
    have hl : ∀ l : Fin (N / k), ∫ Z, S.indicator (1 : Config d k → ℝ) (Z ∘ blockEmb l) ∂μ
          = (margLE k hk μ).real S := by
      intro l
      have hm' : Measurable fun Z : Config d N => Z ∘ blockEmb l := by fun_prop
      have := integral_map hm'.aemeasurable (μ := μ)
        (measurable_one.indicator hS).aestronglyMeasurable (f := S.indicator (1 : Config d k → ℝ))
      rw [← this, map_comp_injective_eq_margLE hk hμ (blockEmb_injective l), integral_indicator_one hS]
    simp only [blockAvg]
    rw [integral_const_mul, integral_finsetSum _ fun l _ =>
      Integrable.of_bound (measurable_blockInd hS l).aestronglyMeasurable 1
        (ae_of_all _ fun Z => by
          have := blockInd_mem S l Z
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])]
    simp only [hl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have h := (restricted_variance (prodLaw ρ N) (measurable_blockAvg hS)
    (blockAvg_mem S hL) ((prodLaw ρ k).real S) hE).trans (Real.sqrt_le_sqrt
      (integral_blockAvg_sub_sq_le (densMeas ρ) hS hL))
  have hml : Measurable (fun (Z : Config d N) i => Z (Fin.castLE hk i)) := by fun_prop
  rw [hm, measureReal_def, margLE, Measure.map_apply hml hS, Measure.restrict_apply (hml hS)] at h
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness),
    ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  exact (sub_le_iff_le_add'.mp h)

#print axioms event_bound
end KineticRiesz.Pro.Tagged
