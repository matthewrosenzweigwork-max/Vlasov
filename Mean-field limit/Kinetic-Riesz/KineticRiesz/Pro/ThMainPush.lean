module

public import KineticRiesz.Pro.ThMainTrunc
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

theorem push_compact (hf : IsProbDensity f) (hfm : Measurable f)
    {ψ : Phase d → Phase d} (hψ : Measurable ψ)
    {u : Phase d → ℝ} (hu : Continuous u) (hu0 : ∀ z, 0 ≤ u z)
    (he : (densMeas f).map ψ = densMeas u) (hR : ∀ z, f z ≠ 0 → ‖ψ z‖ ≤ R) :
    (∀ z, R < ‖z‖ → u z = 0) ∧ HasCompactSupport u ∧ IsProbDensity u := by
  have hp := restore_densMeas_isProb hf
  have hsupport : ∀ᵐ y ∂(densMeas u), ‖y‖ ≤ R := by
    rw [← he, ae_map_iff hψ.aemeasurable (measurableSet_le measurable_norm measurable_const),
      densMeas, ae_withDensity_iff hfm.ennreal_ofReal]
    exact ae_of_all _ fun z hz => hR z (fun h => hz (by simp [h]))
  rw [densMeas, ae_withDensity_iff hu.measurable.ennreal_ofReal] at hsupport
  have hz : ∀ z, R < ‖z‖ → u z = 0 := by
    intro z hz
    by_contra hne
    have ho := (isOpen_lt (continuous_const (y:=R)) (continuous_norm (E:=Phase d))).inter
      (isOpen_lt (continuous_const (y:=0)) hu)
    have hn := ho.measure_pos volume ⟨z, hz, lt_of_le_of_ne (hu0 z) (Ne.symm hne)⟩
    apply hn.ne'
    refine measure_mono_null ?_ (ae_iff.mp hsupport)
    intro y hy h
    exact (not_le.mpr hy.1) (h (ENNReal.ofReal_pos.mpr hy.2).ne')
  have hcc : HasCompactSupport u := HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun z h => hz z (by simpa [Metric.mem_closedBall] using h))
  have hi : Integrable u volume := hu.integrable_of_hasCompactSupport hcc
  refine ⟨hz,hcc,hu0,hi,?_⟩
  have hh := congrArg (fun (μ : Measure (Phase d)) => μ univ) he
  change ((densMeas f).map ψ) univ = (densMeas u) univ at hh
  rw [Measure.map_apply hψ MeasurableSet.univ, preimage_univ,measure_univ,
    densMeas,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hu0)] at hh
  exact ENNReal.ofReal_eq_one.mp hh.symm

theorem slab_compact (hfs : HasCompactSupport f) (hΦ : IsRieszCharSol s f T Φ) :
    ∃ R : ℝ, 0 < R ∧ (∀ z, f z ≠ 0 → ‖z‖ ≤ R) ∧
      (∀ t : Icc (0:ℝ) T, ∀ z, f z ≠ 0 → ‖Φ t z‖ ≤ R) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t u : Icc (0:ℝ) T,
        dist t u < δ → ∀ z, f z ≠ 0 → ‖Φ t z - Φ u z‖ ≤ ε := by
  have hk := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).prod hfs.isCompact
  have hc := hΦ.flow_continuous.mono (Set.prod_mono (Subset.refl _) (subset_univ (tsupport f)))
  obtain ⟨B,hB⟩ := (hk.image_of_continuousOn hc).isBounded.exists_norm_le
  obtain ⟨A,hA⟩ := hfs.isCompact.isBounded.exists_norm_le
  refine ⟨max 1 (max A B), zero_lt_one.trans_le (le_max_left _ _),
    (fun z hz => (hA _ (subset_tsupport f hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _))),
    (fun t z hz => (hB _ ⟨(t,z),⟨t.2,subset_tsupport f hz⟩,rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))), fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ,hδ, fun t u htu z hz => ?_⟩
  rw [← dist_eq_norm]
  exact (h (x := (t,z)) ⟨t.2,subset_tsupport f hz⟩
      (y := (u,z)) ⟨u.2,subset_tsupport f hz⟩
      (by simpa [Prod.dist_eq, Subtype.dist_eq, max_lt_iff,hδ] using htu)).le

#print axioms slab_compact

