module
public import KineticRiesz.Impl.LaneA.WeakStrong
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {S : ℝ}

theorem Distrib.shrink {V : ℝ → Z d → Z d} (h : Distrib μ V T) (hst : S ≤ T) :
    Distrib μ V S := by
  have hsub := Ioo_subset_Ioo (le_refl (0 : ℝ)) hst
  refine ⟨h.1.mono (Icc_subset_Icc (le_refl 0) hst),?_⟩
  intro φ hr hc hs
  obtain ⟨hi,hz,he⟩ := h.2 φ hr hc (hs.trans (prod_mono hsub (subset_refl _)))
  refine ⟨hi.mono_set hsub, ae_mono (Measure.restrict_mono hsub le_rfl) hz,?_⟩
  have hi' : (Ioo 0 S).indicator (rate μ V φ) = rate μ V φ := by
    ext t
    by_cases ht : t ∈ Ioo 0 S
    · exact indicator_of_mem ht _
    rw [indicator_of_notMem ht]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards with z
    have hu : (t,z) ∉ tsupport φ := fun h => ht (hs h).1
    change fderiv ℝ φ (t,z) (1,V t z) = 0
    rw [fderiv_of_notMem_tsupport ℝ hu,zero_apply]
  calc
    _ = ∫ t in Ioo 0 T,(Ioo 0 S).indicator (rate μ V φ) t := by
      rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hsub]
    _ = 0 := by rw [hi',he]

abbrev WeakBranch (s : ℝ) (T : ℝ) (μ : ℝ → ProbabilityMeasure (Z d)) (G : ℝ → E d → E d) :=
  (3 ≤ d ∧ ∃ p : ℝ, (1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
      ((d : ℝ) - 1) / (d - 1 - s) ≤ p) ∧ SpatialL2Lp T μ p) ∨
    (d = 2 ∧ ForceL1W1Inf T G)

theorem WeakBranch.shrink (h : WeakBranch s T μ G) (hs : EqRange d s) (hst : S ≤ T) :
    LpRange s μ S ∨ LipRange G S := by
  have hsub := Ioo_subset_Ioo (le_refl (0 : ℝ)) hst
  have hle : volume.restrict (Ioo 0 S) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono hsub le_rfl
  rcases h with ⟨hd,p,⟨hp,hp',hq,_⟩,r,hr,hr0,he,hi⟩ | ⟨_,a,ha,hl⟩
  · have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hs' : s + 2 < d := by
      rcases hs with ⟨_,_⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨_,h⟩
      · omega
      · norm_num at h ⊢; linarith
      · norm_num at h ⊢; linarith
      · linarith
    exact Or.inl ⟨hs',p,hp,hp',hq,r,hr,hr0,ae_mono hle he,
      (lintegral_mono' hle le_rfl).trans_lt hi⟩
  · exact Or.inr ⟨a,ha.mono_set hsub,ae_mono hle hl⟩

theorem weighted_identification (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (hr : ContDiffOn ℝ 2 K {0}ᶜ) (hk : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hg : IsDistribSolution f₀ T μ G) (hG : IsForceOf K T μ G)
    (hρ : WeakBranch s T μ G) (hst : S ≤ T)
    (h : IsWeightedCharSol K w f₀ S f Φ) :
    ∀ t ∈ Icc 0 S, (μ t : Measure (Phase d)) =
      volume.withDensity (fun z => ENNReal.ofReal (f t z)) := by
  by_cases hS : 0 < S
  · have : NeZero d := ⟨by omega⟩
    obtain ⟨ν,h0,he,hf⟩ := weighted_law hd hs hr hk hw hS h (μ := μ) hg.2.1
    have hdistr : Distrib μ (kinetic G) T := ⟨hg.1,hg.2.2.2⟩
    obtain ⟨D,hD⟩ := kernel_envelope hs0 hr hk
    have hforce : ∀ᵐ t ∂volume.restrict (Ioo 0 S), ∀ᵐ x, represents K (G t) (rho μ t) x :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hst) le_rfl) hG
    have hsol := identify_solution hS h0 (hdistr.shrink hst) hf
      (real_strong hd hs hr hk hw h he) (measurable_of_continuousOn_compl_singleton 0 hr.continuousOn)
        hforce hs0 hD (hρ.shrink hs hst)
    exact fun t ht => (hsol t ht).trans (he t ht)
  · intro t ht
    obtain rfl : t = 0 := le_antisymm (ht.2.trans (not_lt.mp hS)) ht.1
    have hpush := h.pushforward 0 ht
    rw [show Φ 0 = id from funext h.flow_zero,Measure.map_id] at hpush
    exact hg.2.1.trans hpush

abbrev WeakExtension : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (s : ℝ) (_hs0 : 0 ≤ s) (_hs : EqRange d s)
    (K : Pos d → Pos d) (_hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (_hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (_hw : IsAdmissibleWeight w) (_hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (_hg : IsDistribSolution f₀ T g G) (_hG : IsForceOf K T g G)
    (_hρ : WeakBranch s T g G),
    ∃ b : ℝ≥0, T < b ∧ ∃ f Φ, IsWeightedCharSol K w f₀ b f Φ

theorem weak_of_extension (hext : WeakExtension) : Consequences.Weak := by
  intro d hd s hs0 hs K hr CK hk w f₀ hw hl T μ G hg hG hρ
  exact Consequences.weak_of_extension_and_identification hd s hs0 hs K hr CK hk w f₀ hw T μ
    (hext hd s hs0 hs K hr CK hk w f₀ hw hl T μ G hg hG hρ)
    (fun _ _ h => weighted_identification hd hs0 hs hr hk hw hg hG hρ le_rfl h)

end KineticRiesz.Impl.LaneA.WeakEnvelope
