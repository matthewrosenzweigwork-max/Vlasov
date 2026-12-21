module

public import KineticRiesz.Frozen.Shared.Config
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Order.ProjIcc

/-!
# prop:criterion, #chain: a.e. chain rule along flows (l.971-973)

* `exists_lipschitzOnWith_of_isCompact`: a locally Lipschitz function is Lipschitz on compact subsets.
* `ae_differentiableAt_of_locallyLipschitzOn`: Rademacher on an open subset of `ℝ × 𝔻^N`.
* `continuousOn_flow_prod`: a flow of a Lipschitz field is jointly continuous in `(t, Z)`.
* `ae_hasDerivAt_comp_flow`: "Along almost every trajectory the locally Lipschitz comparison functions
  satisfy the chain rule almost everywhere in time, by differentiability almost everywhere, volume
  preservation and Fubini."
* `lipschitzOnWith_comp_flow`: `t ↦ Q t (y t)` is Lipschitz on `[a,b]`.
Consumers: #stopping (eq:pathratio via #gronwall) and #survivor (joint measurability).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

/-! Shortcut instances: instance search does not find these through the nested `Pos`/`Phase`/`Config`
volumes in this import set. They are only made local instances. -/
theorem sigmaFinite_volume_pos : SigmaFinite (volume : Measure (Pos d)) := inferInstance
theorem isAddHaarMeasure_volume_pos : (volume : Measure (Pos d)).IsAddHaarMeasure := inferInstance
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
theorem isAddHaarMeasure_volume_phase : (volume : Measure (Phase d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
attribute [local instance] isAddHaarMeasure_volume_phase
theorem isAddHaarMeasure_volume_config : (volume : Measure (Config d N)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _
attribute [local instance] isAddHaarMeasure_volume_config
theorem isAddHaarMeasure_volume_rconfig : (volume : Measure (ℝ × Config d N)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
attribute [local instance] isAddHaarMeasure_volume_rconfig

theorem exists_lipschitzOnWith_of_isCompact {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {s K : Set α} {f : α → β} (hf : LocallyLipschitzOn s f)
    (hK : IsCompact K) (hKs : K ⊆ s) : ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  classical
  have hloc : ∀ x : K, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
      LipschitzOnWith L f (Metric.ball (x : α) r ∩ s) := by
    intro x
    obtain ⟨L, t, ht, hL⟩ := hf (hKs x.2)
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1 ht
    exact ⟨r, hr, L, hL.mono hrt⟩
  choose r hr L hL using hloc
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x : α) (r x))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩)
  obtain ⟨δ, hδ, hδc⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : F => Metric.ball ((i : K) : α) (r i)) hK (fun _ => Metric.isOpen_ball) (by
      intro x hx
      have := hF hx
      simp only [mem_iUnion] at this ⊢
      obtain ⟨i, hi, hx⟩ := this
      exact ⟨⟨i, hi⟩, hx⟩)
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.1
    (hK.image_of_continuousOn (hf.continuousOn.mono hKs)).isBounded
  refine ⟨F.sup L + Real.toNNReal (M / δ), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hM' : dist (f x) (f y) ≤ M := hM (mem_image_of_mem f hx) (mem_image_of_mem f hy)
  have hM0 : 0 ≤ M := dist_nonneg.trans hM'
  have hMδ : M / δ ≤ (Real.toNNReal (M / δ) : ℝ) := Real.le_coe_toNNReal _
  have hL0 : (0 : ℝ) ≤ (F.sup L : ℝ≥0) := NNReal.coe_nonneg _
  have hT0 : (0 : ℝ) ≤ (Real.toNNReal (M / δ) : ℝ) := NNReal.coe_nonneg _
  push_cast
  by_cases hxy : dist x y < δ
  · obtain ⟨i, hi⟩ := hδc x hx
    have hxb : x ∈ Metric.ball ((i : K) : α) (r i) ∩ s := ⟨hi (Metric.mem_ball_self hδ), hKs hx⟩
    have hyb : y ∈ Metric.ball ((i : K) : α) (r i) ∩ s :=
      ⟨hi (by rw [Metric.mem_ball, dist_comm]; exact hxy), hKs hy⟩
    have h1 := (hL i).dist_le_mul x hxb y hyb
    have hLi : (L i : ℝ) ≤ (F.sup L : ℝ≥0) := by exact_mod_cast Finset.le_sup (f := L) i.2
    calc dist (f x) (f y) ≤ L i * dist x y := h1
      _ ≤ ((F.sup L : ℝ≥0) + (Real.toNNReal (M / δ) : ℝ)) * dist x y :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · push_neg at hxy
    have h2 : M ≤ M / δ * dist x y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hxy hM0
    calc dist (f x) (f y) ≤ M := hM'
      _ ≤ M / δ * dist x y := h2
      _ ≤ ((F.sup L : ℝ≥0) + (Real.toNNReal (M / δ) : ℝ)) * dist x y :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

/-- Rademacher for a function locally Lipschitz on a set, on an open subset of it. -/
theorem ae_differentiableAt_of_locallyLipschitzOn {s U : Set (ℝ × Config d N)}
    {f : ℝ × Config d N → ℝ} (hf : LocallyLipschitzOn s f) (hU : IsOpen U) (hUs : U ⊆ s) :
    ∀ᵐ p ∂(volume : Measure (ℝ × Config d N)), p ∈ U → DifferentiableAt ℝ f p := by
  have hloc : ∀ p : U, ∃ r : ℝ, 0 < r ∧ Metric.ball (p : ℝ × Config d N) r ⊆ U ∧
      ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball (p : ℝ × Config d N) r) := by
    intro p
    obtain ⟨L, t, ht, hL⟩ := hf (hUs p.2)
    obtain ⟨r₁, hr₁, hr₁t⟩ := Metric.mem_nhdsWithin_iff.1 ht
    obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.isOpen_iff.1 hU p p.2
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂U, L, hL.mono fun x hx => hr₁t
        ⟨Metric.ball_subset_ball (min_le_left _ _) hx,
          hUs (hr₂U (Metric.ball_subset_ball (min_le_right _ _) hx))⟩⟩
  choose r hr hrU L hL using hloc
  obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : U => Metric.ball (p : ℝ × Config d N) (r p)) (fun _ => Metric.isOpen_ball)
  have hcover : U ⊆ ⋃ p ∈ S, Metric.ball (p : ℝ × Config d N) (r p) := by
    rw [hSU]; intro x hx; exact mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  have hae : ∀ᵐ x ∂(volume : Measure (ℝ × Config d N)), ∀ p ∈ S,
      x ∈ Metric.ball (p : ℝ × Config d N) (r p) → DifferentiableAt ℝ f x := by
    rw [ae_ball_iff hSc]
    intro p _
    filter_upwards [(hL p).ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hxb
    exact (hx hxb).differentiableAt (Metric.isOpen_ball.mem_nhds hxb)
  filter_upwards [hae] with x hx hxU
  obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.1 (hcover hxU)
  exact hx p hpS hxp

/-- A flow of a Lipschitz field is jointly continuous on `[a,T] × 𝔻^N`. -/
theorem continuousOn_flow_prod {G : Config d N → Config d N} {L : ℝ≥0} (hG : LipschitzWith L G)
    {a T : ℝ} {Y : ℝ → Config d N → Config d N}
    (hYc : ∀ Z, ContinuousOn (fun u => Y u Z) (Icc a T))
    (hYd : ∀ Z, ∀ t ∈ Icc a T, HasDerivWithinAt (fun u => Y u Z) (G (Y t Z)) (Icc a T) t)
    (hYa : ∀ Z, Y a Z = Z) :
    ContinuousOn (fun p : ℝ × Config d N => Y p.1 p.2) (Icc a T ×ˢ univ) := by
  have hnh : ∀ s ∈ Ico a T, Icc a T ∈ 𝓝[≥] s := fun s hs =>
    mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)
  have hdist : ∀ t ∈ Icc a T, ∀ Z Z', dist (Y t Z) (Y t Z') ≤ dist Z Z' * Real.exp (L * (t - a)) := by
    intro t ht Z Z'
    exact dist_le_of_trajectories_ODE (v := fun _ => G) (K := L) (fun _ => hG) (hYc Z)
      (fun s hs => (hYd Z s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hnh s hs)) (hYc Z')
      (fun s hs => (hYd Z' s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hnh s hs))
      (by rw [hYa, hYa]) t ht
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _
    (Real.toNNReal (Real.exp (L * (T - a)))) (fun t ht => ?_) (fun Z _ => hYc Z)
  refine LipschitzOnWith.of_dist_le_mul fun Z _ Z' _ => ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  refine (hdist t ht Z Z').trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) L.coe_nonneg)

/-- #chain: the a.e. chain rule along a measure-preserving flow. -/
theorem ae_hasDerivAt_comp_flow {Q : ℝ → Config d N → ℝ} {T : ℝ}
    (hQ : LocallyLipschitzOn (Icc 0 T ×ˢ univ) (fun p : ℝ × Config d N => Q p.1 p.2))
    {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) {G : Config d N → Config d N}
    {Y : ℝ → Config d N → Config d N}
    (hYd : ∀ Z, ∀ t ∈ Icc a T, HasDerivWithinAt (fun u => Y u Z) (G (Y t Z)) (Icc a T) t)
    (hYmp : ∀ t ∈ Icc a T, MeasurePreserving (Y t) volume volume)
    (hYj : ContinuousOn (fun p : ℝ × Config d N => Y p.1 p.2) (Icc a T ×ˢ univ)) :
    ∀ᵐ Z ∂(volume : Measure (Config d N)), ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo a T →
      HasDerivAt (fun u => Q u (Y u Z))
        (fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) (t, Y t Z) (1, G (Y t Z))) t := by
  set Qu := fun p : ℝ × Config d N => Q p.1 p.2 with hQu
  have hU : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set (Config d N))) := isOpen_Ioo.prod isOpen_univ
  have hdiff := ae_differentiableAt_of_locallyLipschitzOn hQ hU
    (prod_mono Ioo_subset_Icc_self subset_rfl)
  set B := {p : ℝ × Config d N | ¬ (p ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (Config d N)) →
    DifferentiableAt ℝ Qu p)} with hBdef
  have hB : (volume : Measure (ℝ × Config d N)) B = 0 := ae_iff.1 hdiff
  set NB := toMeasurable (volume : Measure (ℝ × Config d N)) B
  have hNBm : MeasurableSet NB := measurableSet_toMeasurable _ _
  have hNB0 : (volume.prod volume : Measure (ℝ × Config d N)) NB = 0 := by
    rw [← Measure.volume_eq_prod, measure_toMeasurable]; exact hB
  set Ψ : ℝ × Config d N → ℝ × Config d N := fun p => (p.1, Y (projIcc a T haT p.1) p.2) with hΨdef
  have hΨc : Continuous Ψ := by
    refine continuous_fst.prodMk ?_
    have hg : Continuous fun p : ℝ × Config d N => (((projIcc a T haT p.1 : Icc a T) : ℝ), p.2) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
    exact hYj.comp_continuous hg fun p => ⟨Subtype.mem _, mem_univ _⟩
  set E := (Ioo a T ×ˢ (univ : Set (Config d N))) ∩ Ψ ⁻¹' NB with hEdef
  have hEm : MeasurableSet E := (measurableSet_Ioo.prod MeasurableSet.univ).inter (hΨc.measurable hNBm)
  have hE0 : (volume.prod volume : Measure (ℝ × Config d N)) E = 0 := by
    rw [Measure.prod_apply hEm]
    have hle : ∀ t, (volume : Measure (Config d N)) (Prod.mk t ⁻¹' E) ≤
        volume (Prod.mk t ⁻¹' NB) := by
      intro t
      by_cases ht : t ∈ Ioo a T
      · have hslice : Prod.mk t ⁻¹' E = Y t ⁻¹' (Prod.mk t ⁻¹' NB) := by
          ext Z
          simp only [hEdef, hΨdef, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, ht,
            true_and, projIcc_of_mem haT (Ioo_subset_Icc_self ht)]
        rw [hslice, (hYmp t (Ioo_subset_Icc_self ht)).measure_preimage
          (measurable_prodMk_left hNBm).nullMeasurableSet]
      · have : Prod.mk t ⁻¹' E = ∅ := by
          ext Z; simp only [hEdef, mem_preimage, mem_inter_iff, mem_prod, ht, false_and,
            mem_empty_iff_false]
        rw [this, measure_empty]; exact zero_le
    refine le_antisymm ?_ zero_le
    calc ∫⁻ t, (volume : Measure (Config d N)) (Prod.mk t ⁻¹' E)
        ≤ ∫⁻ t, (volume : Measure (Config d N)) (Prod.mk t ⁻¹' NB) := lintegral_mono hle
      _ = 0 := by rw [← Measure.prod_apply hNBm]; exact hNB0
  have hae : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × Config d N)), p ∉ E :=
    measure_eq_zero_iff_ae_notMem.1 hE0
  have hae2 : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ Z ∂(volume : Measure (Config d N)), (t, Z) ∉ E :=
    Measure.ae_ae_of_ae_prod hae
  have hae3 : ∀ᵐ Z ∂(volume : Measure (Config d N)), ∀ᵐ t ∂(volume : Measure ℝ), (t, Z) ∉ E :=
    (Measure.ae_ae_comm (p := fun t Z => (t, Z) ∉ E) hEm.compl).1 hae2
  filter_upwards [hae3] with Z hZ
  filter_upwards [hZ] with t htE ht
  have hΨt : Ψ (t, Z) = (t, Y t Z) := by
    simp only [hΨdef, projIcc_of_mem haT (Ioo_subset_Icc_self ht)]
  have hnot : (t, Y t Z) ∉ NB := fun h => htE ⟨⟨ht, mem_univ _⟩, by
    show Ψ (t, Z) ∈ NB
    rw [hΨt]; exact h⟩
  have hdt : DifferentiableAt ℝ Qu (t, Y t Z) := by
    by_contra hnd
    exact hnot (subset_toMeasurable _ _ (show (t, Y t Z) ∈ B from fun h =>
      hnd (h ⟨⟨ha.trans_lt ht.1, ht.2⟩, mem_univ _⟩)))
  have hγ : HasDerivAt (fun u => (u, Y u Z)) ((1 : ℝ), G (Y t Z)) t :=
    (hasDerivAt_id' t).prodMk ((hYd Z t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  exact hdt.hasFDerivAt.comp_hasDerivAt t hγ

/-- Along a trajectory, `t ↦ Q t (y t)` is Lipschitz on `[a,b] ⊆ [0,T]`. -/
theorem lipschitzOnWith_comp_flow {Q : ℝ → Config d N → ℝ} {T : ℝ}
    (hQ : LocallyLipschitzOn (Icc 0 T ×ˢ univ) (fun p : ℝ × Config d N => Q p.1 p.2))
    {a b : ℝ} (ha : 0 ≤ a) (hbT : b ≤ T) {G : Config d N → Config d N} (hGc : Continuous G)
    {y : ℝ → Config d N} (hyd : ∀ t ∈ Icc a b, HasDerivWithinAt y (G (y t)) (Icc a b) t) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun u => Q u (y u)) (Icc a b) := by
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hyd t ht).continuousWithinAt
  set γ : ℝ → ℝ × Config d N := fun u => (u, y u)
  have hγc : ContinuousOn γ (Icc a b) := continuousOn_id.prodMk hyc
  have hK : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγc
  have hKs : γ '' Icc a b ⊆ Icc 0 T ×ˢ univ := by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨⟨ha.trans hu.1, hu.2.trans hbT⟩, mem_univ _⟩
  obtain ⟨LQ, hLQ⟩ := exists_lipschitzOnWith_of_isCompact hQ hK hKs
  have hγd : ∀ t ∈ Icc a b, HasDerivWithinAt γ ((1 : ℝ), G (y t)) (Icc a b) t := fun t ht =>
    ((hasDerivAt_id' t).hasDerivWithinAt).prodMk (hyd t ht)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => ((1 : ℝ), G (y t))) (s := Icc a b)
    (continuousOn_const.prodMk (hGc.comp_continuousOn hyc))
  have hγL : LipschitzOnWith (Real.toNNReal C) γ (Icc a b) := by
    refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hγd fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hC t ht).trans (le_max_left _ _)
  exact ⟨LQ * Real.toNNReal C, hLQ.comp hγL (mapsTo_image _ _)⟩

end KineticRiesz.Impl.LaneE.Criterion
