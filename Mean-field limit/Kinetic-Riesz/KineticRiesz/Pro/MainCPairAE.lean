module
public import KineticRiesz.Pro.MainCAE
public import KineticRiesz.Pro.MainCProjDeriv

/-! Rademacher on the pair slab. This is the ordered pair analogue
of CriterionChain.ae_differentiableAt_of_locallyLipschitzOn. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

theorem pair_haar : (volume : Measure (Phase d × Phase d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
attribute [local instance] pair_haar

theorem time_pair_haar : (volume : Measure (ℝ × Phase d × Phase d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
attribute [local instance] time_pair_haar

theorem pair_diff_of_lip {s U : Set (ℝ × Phase d × Phase d)}
    {f : ℝ × Phase d × Phase d → ℝ} (hf : LocallyLipschitzOn s f) (hU : IsOpen U) (hUs : U ⊆ s) :
    ∀ᵐ p ∂(volume : Measure (ℝ × Phase d × Phase d)), p ∈ U → DifferentiableAt ℝ f p := by
  have hloc : ∀ p : U, ∃ r : ℝ, 0 < r ∧ Metric.ball (p : ℝ × Phase d × Phase d) r ⊆ U ∧
      ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball (p : ℝ × Phase d × Phase d) r) := by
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
    (fun p : U => Metric.ball (p : ℝ × Phase d × Phase d) (r p)) (fun _ => Metric.isOpen_ball)
  have hcover : U ⊆ ⋃ p ∈ S, Metric.ball (p : ℝ × Phase d × Phase d) (r p) := by
    rw [hSU]; intro x hx; exact mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  have hae : ∀ᵐ x ∂(volume : Measure (ℝ × Phase d × Phase d)), ∀ p ∈ S,
      x ∈ Metric.ball (p : ℝ × Phase d × Phase d) (r p) → DifferentiableAt ℝ f x := by
    rw [ae_ball_iff hSc]
    intro p _
    filter_upwards [(hL p).ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hxb
    exact (hx hxb).differentiableAt (Metric.isOpen_ball.mem_nhds hxb)
  filter_upwards [hae] with x hx hxU
  obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.1 (hcover hxU)
  exact hx p hpS hxp

theorem pair_ae (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), t ∈ Ioo (0:ℝ) T ∧
      ∀ᵐ p ∂(densMeas (f t)).prod (densMeas (f t)), DifferentiableAt ℝ U (t,p) := by
  have ho : IsOpen (Ioo (0:ℝ) T ×ˢ (univ : Set (Phase d × Phase d))) :=
    isOpen_Ioo.prod isOpen_univ
  have h := pair_diff_of_lip hU ho (prod_mono Ioo_subset_Icc_self subset_rfl)
  rw [Measure.volume_eq_prod] at h
  have hne (x : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hne 0),
    ae_restrict_of_ae (hne T), ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h)]
    with t ht ht0 htT h'
  have ht' : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
  refine ⟨ht', ?_⟩
  have hm := (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  unfold densMeas
  rw [prod_withDensity hm hm, ← Measure.volume_eq_prod]
  exact ae_iff.mpr (withDensity_absolutelyContinuous _ _
    (ae_iff.mp (h'.mono fun p hp => hp ⟨ht',mem_univ _⟩)))

#print axioms pair_ae
end KineticRiesz.Pro.MainC
