module
public import KineticRiesz.Pro.PrManyAssembly
public import KineticRiesz.Impl.LaneA.ThClassProb

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.ThClass
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
attribute [local instance] phaseHaar configHaar

variable {d q n N : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t s r E L η : ℝ} {side : Fin n → Fin q → ℕ}

theorem earlier_symm_dom {R : Measure (Config d n)} (hR : IsSymmetric R)
    (h0 : ∀ h1 : 1 ≤ n, R.map (fun z => z ⟨0,h1⟩) ≤ ENNReal.ofReal (1+η) • densMeas μ)
    (i : Fin n) :
    R.map (fun z => z i) ≤ ENNReal.ofReal (1+η) • densMeas μ := by
  have hn : 1 ≤ n := Nat.zero_lt_of_lt i.isLt
  let o : Fin n := ⟨0,hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap o i
  have hmap : (fun z : Config d n => z i) = (fun z : Config d n => z o) ∘ (fun z => z ∘ σ) := by
    funext z
    simp [σ]
  rw [hmap,← Measure.map_map (measurable_pi_apply _) (show Measurable (fun z : Config d n => z ∘ σ)
    from measurable_pi_iff.mpr fun j => measurable_pi_apply (σ j)), hR σ]
  exact h0 hn

theorem shave_loss_mean (hb : BumpWith q hq c h μ) (hu : 0 < u) :
    ∫ z, 1 - retentionFactor μ u z ∂densMeas μ = 1 - massKept μ u := by
  have hρ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hw : Measurable (retentionFactor μ u) := measurable_retentionFactor hb
  have hI : Integrable (retentionFactor μ u) (densMeas μ) := Integrable.of_bound
    hw.aestronglyMeasurable 1 (ae_of_all _ fun z =>
      (Real.norm_of_nonneg (retentionFactor_bounds hb hu z).1).trans_le
        (retentionFactor_bounds hb hu z).2)
  rw [integral_sub (integrable_const _) hI]
  simp only [integral_const,probReal_univ,one_smul]
  congr 1
  unfold densMeas
  have hm := (bump_contDiff hb (n:=0)).continuous.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (bump_nonneg hb z),smul_eq_mul]
  exact retentionFactor_mul hb hu z

theorem shave_loss_coordinate (hb : BumpWith q hq c h μ) (hu : 0 < u) (hη : 0 ≤ η)
    {R : Measure (Config d n)} [IsProbabilityMeasure R] (i : Fin n)
    (hR : R.map (fun z => z i) ≤ ENNReal.ofReal (1+η) • densMeas μ) :
    ∫ Z, 1 - retentionFactor μ u (Z i) ∂R ≤ (1+η) * (1 - massKept μ u) := by
  let g := fun z => 1 - retentionFactor μ u z
  have hg : Measurable g := measurable_const.sub (measurable_retentionFactor hb)
  have h0 (z : Phase d) : 0 ≤ g z := sub_nonneg.mpr (retentionFactor_bounds hb hu z).2
  have h1 (z : Phase d) : g z ≤ 1 := sub_le_self _ (retentionFactor_bounds hb hu z).1
  have hμ : IsProbabilityMeasure (densMeas μ) :=
    restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hL : Integrable (fun Z => g (Z i)) R := Integrable.of_bound
    (hg.comp (measurable_pi_apply i)).aestronglyMeasurable 1
    (ae_of_all _ fun Z => (Real.norm_of_nonneg (h0 (Z i))).trans_le (h1 (Z i)))
  have hH : Integrable g (densMeas μ) := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun z => (Real.norm_of_nonneg (h0 z)).trans_le (h1 z))
  have hR' :
      ∫⁻ Z, ENNReal.ofReal (g (Z i)) ∂R ≤
        ENNReal.ofReal (1+η) * (∫⁻ z, ENNReal.ofReal (g z) ∂densMeas μ) := by
    rw [← lintegral_map hg.ennreal_ofReal (measurable_pi_apply i)]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂(ENNReal.ofReal (1+η) • densMeas μ) :=
        lintegral_mono' hR le_rfl
      _ = _ := lintegral_smul_measure (ENNReal.ofReal (1+η)) _
  rw [← ofReal_integral_eq_lintegral_ofReal hL (ae_of_all _ fun z => h0 (z i)),
      ← ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ h0),
      ← ENNReal.ofReal_mul (show 0 ≤ 1+η by linarith),shave_loss_mean hb hu] at hR'
  have hM : massKept μ u ≤ 1 := (mass_bounds hb hu).2.le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (sub_nonneg.mpr hM))).1 hR'

theorem thinReps_loss (hb : BumpWith q hq c h μ) (hu : 0 < u) (hη : 0 ≤ η)
    {R : Measure (Config d n)} [IsProbabilityMeasure R]
    (hR : ∀ i, R.map (fun z => z i) ≤ ENNReal.ofReal (1+η) • densMeas μ) :
    1 - (thinReps μ u R univ).toReal ≤ (n:ℝ) * ((1+η) * (1 - massKept μ u)) := by
  let w := fun Z : Config d n => ∏ i, retentionFactor μ u (Z i)
  have hm : Measurable w := Finset.measurable_prod _ fun i _ =>
    (measurable_retentionFactor hb).comp (measurable_pi_apply i)
  have hw0 (Z : Config d n) : 0 ≤ w Z :=
    Finset.prod_nonneg fun i _ => (retentionFactor_bounds hb hu (Z i)).1
  have hw1 (Z : Config d n) : w Z ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (retentionFactor_bounds hb hu (Z i)).1)
      (fun i _ => (retentionFactor_bounds hb hu (Z i)).2)
  have hwI : Integrable w R := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun z => (Real.norm_of_nonneg (hw0 z)).trans_le (hw1 z))
  have hB (i : Fin n) : Integrable (fun Z => 1 - retentionFactor μ u (Z i)) R := by
    refine Integrable.of_bound ((measurable_const.sub (measurable_retentionFactor hb)).comp
      (measurable_pi_apply i)).aestronglyMeasurable 1 (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (retentionFactor_bounds hb hu (Z i)).2)]
    exact sub_le_self _ (retentionFactor_bounds hb hu (Z i)).1
  have he : (thinReps μ u R univ).toReal = ∫ Z, w Z ∂R := by
    unfold thinReps
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwI (ae_of_all _ hw0),ENNReal.toReal_ofReal]
    exact integral_nonneg hw0
  rw [he]
  calc
    _ = ∫ Z, (1-w Z) ∂R := by rw [integral_sub (integrable_const _) hwI]; simp
    _ ≤ ∫ Z, ∑ i, (1-retentionFactor μ u (Z i)) ∂R :=
      integral_mono ((integrable_const _).sub hwI) (integrable_finsetSum _ fun i _ => hB i)
        (fun Z => one_sub_prod_le_sum Finset.univ (fun i => retentionFactor μ u (Z i))
          (fun i => (retentionFactor_bounds hb hu (Z i)).1)
          (fun i => (retentionFactor_bounds hb hu (Z i)).2))
    _ ≤ _ := by
      rw [integral_finsetSum _ fun i _ => hB i]
      refine (Finset.sum_le_sum (g := fun _ => (1+η)*(1-massKept μ u))
        (fun i _ => shave_loss_coordinate hb hu hη i (hR i))).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Bound the loss of a second retention factor by the first loss plus the probability
of its bad event under the original law. The incoming experiment may have any dependence. -/
theorem secondary_loss {α : Type*} [MeasurableSpace α] {P H : Measure α} [IsProbabilityMeasure P]
    (hH : H ≤ P) {G : α → ℝ≥0∞} (hGm : Measurable G) (hG1 : ∀ z, G z ≤ 1)
    {B : Set α} (hB : MeasurableSet B) (hGe : ∀ z ∉ B, G z = 1) :
    1 - H.withDensity G univ ≤ (1 - H univ) + P B := by
  have hfin : H B ≠ ⊤ := (lt_of_le_of_lt (hH _) (measure_lt_top _ _)).ne
  have heq : ∫⁻ z in Bᶜ, G z ∂H = H Bᶜ := by
    calc
      _ = ∫⁻ _z in Bᶜ, (1:ℝ≥0∞) ∂H := setLIntegral_congr_fun hB.compl
        (fun z hz => hGe z hz)
      _ = _ := by simp [Measure.restrict_apply MeasurableSet.univ]
  have hmass : H Bᶜ ≤ H.withDensity G univ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← heq]
    exact lintegral_mono' (Measure.restrict_le_self) le_rfl
  have h0 : H univ ≤ H.withDensity G univ + P B := by
    rw [← measure_add_measure_compl (μ := H) hB]
    exact (add_le_add (hH B) hmass).trans_eq (add_comm _ _)
  have hloss : H univ - H.withDensity G univ ≤ P B :=
    tsub_le_iff_right.2 (h0.trans_eq (add_comm _ _))
  calc
    _ ≤ (1-H univ)+(H univ-H.withDensity G univ) := tsub_le_tsub_add_tsub
    _ ≤ _ := add_le_add le_rfl hloss

end KineticRiesz.Pro.PrMany
