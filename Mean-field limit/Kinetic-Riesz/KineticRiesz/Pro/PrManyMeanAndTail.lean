module
public import KineticRiesz.Pro.PrManyClippedMean

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory ProbabilityTheory Set
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open KineticRiesz.Pro.Class (Vertex massKept trimmed)

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ} {c u : ℝ}
  {μ h : Phase d → ℝ}

/-- Exact normalized weighted mean accounting for the missing diagonal pairs. -/
theorem mean_accounting (ω K V : Fin n → ℝ) (J : Fin n → Fin n → ℝ)
    (hω : ∀ i, 0 ≤ ω i) (hw : ∑ i, ω i = 1) {k g ε₁ ε₂ M : ℝ}
    (hV : ∀ i, V i = k) (hK : ∀ i, |K i-V i| ≤ ε₁)
    (hJd : ∀ i, J i i = 0) (hJ : ∀ i j, i ≠ j → |J i j-g| ≤ ε₂)
    (he : 0 ≤ ε₂) (hg : |g| ≤ M) :
    |(∑ p : Fin n × Fin n, ω p.1*ω p.2*(K p.1+(1/2:ℝ)*J p.1 p.2)) -
      (k+g/2)| ≤ ε₁+ε₂/2+(M/2)*∑ i, ω i^2 := by
  classical
  have hsum : ∑ p : Fin n × Fin n, ω p.1*ω p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,hw,mul_one]
    exact hw
  have hε (i j : Fin n) :
      |(K i+J i j/2)-(k+g/2)| ≤ ε₁+ε₂/2+(if i=j then M/2 else 0) := by
    rw [show K i+J i j/2-(k+g/2) = (K i-k)+(J i j-g)/2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl,hJd,zero_sub,abs_neg]
      linarith only [hK i,hV i,he,hg,show |K i-k| ≤ ε₁ by simpa only [hV] using hK i]
    · rw [if_neg hij,add_zero]
      linarith only [show |K i-k| ≤ ε₁ by simpa only [hV] using hK i,hJ i j hij]
  have hC :
      (∑ p : Fin n × Fin n, ω p.1*ω p.2*(k+g/2)) = k+g/2 := by
    rw [←Finset.sum_mul,hsum,one_mul]
  calc
    _ = |∑ p : Fin n × Fin n, ω p.1*ω p.2*((K p.1+(1/2:ℝ)*J p.1 p.2)-(k+g/2))| := by
      rw [Finset.sum_congr rfl (fun p _ => mul_sub _ _ _),Finset.sum_sub_distrib,hC]
    _ ≤ ∑ p : Fin n × Fin n, ω p.1*ω p.2*(ε₁+ε₂/2+(if p.1=p.2 then M/2 else 0)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hω _) (hω _))]
      exact mul_le_mul_of_nonneg_left (by
          rw [show K p.1+(1/2:ℝ)*J p.1 p.2-(k+g/2) = K p.1+J p.1 p.2/2-(k+g/2) by ring]
          exact hε p.1 p.2)
        (mul_nonneg (hω _) (hω _))
    _ = _ := by
      have hsplit (p : Fin n × Fin n) : ω p.1*ω p.2*(ε₁+ε₂/2+(if p.1=p.2 then M/2 else 0)) =
          ω p.1*ω p.2*(ε₁+ε₂/2)+ω p.1*ω p.2*(if p.1=p.2 then M/2 else 0) := mul_add _ _ _
      rw [Finset.sum_congr rfl (fun p _ => hsplit p),Finset.sum_add_distrib,
        ←Finset.sum_mul,hsum,one_mul,Fintype.sum_prod_type,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte,pow_two]; ring
      · exact fun j _ h => by rw [if_neg (Ne.symm h),mul_zero]
      · simp

/-- The actual expectation of the conditional clipped grid energy is close to the
two reference integrals. No array is substituted for the application array. -/
theorem actual_clipped_mean (e : Fin N ≃ Vertex side) (U : Config d N)
    (hS : ∀ i j, 0 < side i j) (hN : 0 < N) (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (ha : 0 < massKept μ u) (hm : ∀ j z, |μ z - μ (z+U j)| ≤ u/2)
    (s : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    let V := fun p : Phase d × Phase d => clip M (rieszPotential s (p.1.1-p.2.1))
    |(∫ Z, baselineClipped (hq := hq) e U s M Z ∂(prodLaw (trimmed μ u) n)) -
      ((∫ z, clippedKinetic M z ∂densMeas μ) +
        (∫ p, V p ∂((densMeas μ).prod (densMeas μ)))/2)| ≤
      2*M*(1-massKept μ u) + M*(1-(massKept μ u)^2) +
        (M/2)*∑ i, gridWeight N side i^2 := by
  dsimp only
  let P := prodLaw (trimmed μ u) n
  let KV := fun i => ∫ Z, kineticMean (hq := hq) e U M i (Z i) ∂P
  let JV := fun i j => ∫ Z, distinctPairMean (hq := hq) e U s M i j (Z i) (Z j) ∂P
  let V := fun p : Phase d × Phase d => clip M (rieszPotential s (p.1.1-p.2.1))
  let K := ∫ z, clippedKinetic M z ∂densMeas μ
  let J := ∫ p, V p ∂((densMeas μ).prod (densMeas μ))
  have ht : IsProbabilityMeasure (densMeas (trimmed μ u)) :=
    restore_densMeas_isProb (KineticRiesz.Pro.Class.trimmed_spec hb hu ha).1
  have hP : IsProbabilityMeasure P := by unfold P prodLaw; infer_instance
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hV : Measurable V :=
    (show Measurable (clip M) from measurable_const.max (measurable_const.min measurable_id)).comp
      ((restore_measurable_rieszPotential s).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hki (i : Fin n) : Integrable (fun Z => kineticMean (hq := hq) e U M i (Z i)) P := by
    have hm : Measurable (fun Z : Config d n => kineticMean (hq := hq) e U M i (Z i)) :=
      (Finset.measurable_fun_sum _ fun a _ => (clippedKinetic_measurable M).comp
        ((vertexOf_continuous (hq := hq) e U i a).measurable.comp (measurable_pi_apply i))).const_mul _
    exact Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun Z => by simpa using kineticMean_bound (hq := hq) e U hM hS i (Z i))
  have hji (i j : Fin n) : Integrable (fun Z => distinctPairMean (hq := hq) e U s M i j (Z i) (Z j)) P := by
    by_cases hi : i=j
    · simp [distinctPairMean,hi]
    have hm := (Finset.measurable_fun_sum (Finset.univ : Finset (GridIdx (side i))) fun a _ =>
      Finset.measurable_fun_sum (Finset.univ : Finset (GridIdx (side j))) fun b _ =>
        hV.comp (pairV_measurable (hq := hq) e U a b)).const_mul
      ((nodeMass (side := side) i*nodeMass (side := side) j)⁻¹)
    simp only [distinctPairMean,if_neg hi]
    exact Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun Z => by
        simpa only [Real.norm_eq_abs,distinctPairMean,if_neg hi] using
          distinctPairMean_bound (hq := hq) e U s hM hS i j (Z i) (Z j))
  have hE :
      (∫ Z, baselineClipped (hq := hq) e U s M Z ∂P) =
      ∑ p : Fin n × Fin n, gridWeight N side p.1*gridWeight N side p.2*(KV p.1+(1/2:ℝ)*JV p.1 p.2) := by
    unfold baselineClipped clippedKernel
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_const_mul,integral_add (hki p.1) ((hji p.1 p.2).const_mul _),integral_const_mul]
    · exact fun p _ => ((hki p.1).add ((hji p.1 p.2).const_mul _)).const_mul _
  rw [hE]
  have hJ : |J| ≤ M := by
    rw [←Real.norm_eq_abs]
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (densMeas μ).prod (densMeas μ)) (f := V)
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,V] using clip_bound hM _))
  have h := mean_accounting (gridWeight N side) KV (fun _ => K) JV
    (gridWeight_nonneg N side) (weight_sum_of_equiv e hN) (fun _ => rfl)
    (fun i => kinetic_mean_bias e U hS hb hu ha hm i hM)
    (fun i => by simp [JV,distinctPairMean]) (fun i j hij => distinct_mean_bias e U hS hb hu ha hm hij s hM)
    (by
      have h2 : massKept μ u ^ 2 ≤ 1 :=
        pow_le_one₀ ha.le (KineticRiesz.Pro.Class.mass_bounds hb hu).2.le
      nlinarith only [mul_nonneg hM (sub_nonneg.2 h2),hM]) hJ
  exact h.trans_eq (by ring)

end KineticRiesz.Pro.PrMany
