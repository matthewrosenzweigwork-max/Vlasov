module
public import KineticRiesz.Impl.LaneH.SlowUltra.StageCenters
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactMismatch
public import KineticRiesz.Impl.LaneH.SlowUltra.NormalizeTest
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneH
open KineticRiesz.Impl.LaneD
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

/-- One fixed target, terminal time and normalized test, with stage
parameters chosen only afterwards in the exact manuscript order. -/
structure PreparedCompactControlled (d : ℕ) (hd : 2 ≤ d) (s : ℝ) where
  f : Phase d → ℝ
  G₀ : Phase d → ℝ
  T : ℝ
  F : ℝ → Phase d → ℝ
  hT : 0 < T
  hf : IsProbDensity f
  hfC : ContDiff ℝ ∞ f
  hfK : HasCompactSupport f
  hGC : ContDiff ℝ ∞ G₀
  hGK : HasCompactSupport G₀
  hG : IsProbDensity G₀
  hF : IsUniqueSmoothSol s f 0 T F
  ψ : Pos d → ℝ
  χ : Pos d → ℝ
  φ : Pos d → ℝ
  a : ℝ
  ha : 0 < a
  hψc : HasCompactSupport ψ
  L : ℝ≥0
  hψ : LipschitzWith L ψ
  hodd : ∀ x, ψ (swapFirstTwo hd x) = -ψ x
  hχ : ContDiff ℝ ∞ χ
  hχc : HasCompactSupport χ
  hχ1 : ∀ x, χ x ≤ 1
  hφ : φ = fun x => a*ψ x + χ x/2
  hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1
  hφs : ContDiff ℝ ∞ φ
  hφK : HasCompactSupport φ
  hGap : 1/2 < ∫ z, φ z.1 * F T z
  stages : ∀ k ε, 0 < ε → ∃ A : CompactStage hd s f G₀ k ε, A.CenterBounded

theorem preparedCompactControlled_exists (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Nonempty (PreparedCompactControlled d hd s) := by
  obtain ⟨G₀,U,M,hGc,hGK,hG,hU,hUb,hUi,hUj,hAn,hstage⟩ := compact_stage_controlled_exists hd hs hsd
  let c := compactRadial d
  let f := fCirc c c G₀ U
  obtain ⟨hc,hcr,hcs,-,hcsp⟩ := compactRadial_properties (d := d)
  have hcK : HasCompactSupport c := by
    exact (show HasCompactSupport (radialBump (d := d)) from radialBump_compact).mono
      (fun x hx => by change c x ≠ 0 at hx; intro h; exact hx (by simp [c,compactRadial,h]))
  obtain ⟨hf,hfC,hfK⟩ := fCirc_compact hG hGc.continuous.measurable hU.aemeasurable hUb
    hc hc hcs hcs hcsp hcsp
  obtain ⟨T,F,ψ,hT,hF,hψs,hψK,hodd,hoddPos⟩ := fCirc_has_positive_odd_test hd hs hsd hc hc
    hcs.continuous hcK hcr hcr hG hGc.continuous.measurable hU.aemeasurable hUb hAn hf hfC hfK
  have hFT : Continuous (F T) := (SpatialDecay.contDiff_slice ⟨hT.le,le_rfl⟩ hF.1.smooth).continuous
  have hFP := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hf hT le_rfl hT.le hF.1 T ⟨hT.le,le_rfl⟩
  have hFK : HasCompactSupport (F T) := by
    obtain ⟨R,hR⟩ := (KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) _ hf
      (Or.inl ⟨hfC,hfK⟩)).2.1 hfK 1 0 T le_rfl hT.le F hF.1
    exact (isCompact_closedBall (0 : Phase d) R).of_isClosed_subset isClosed_closure (hR T ⟨hT.le,le_rfl⟩)
  obtain ⟨φ,χ,a,ha,hφs,hφK,hφ01,hχs,hχK,hχ01,hφ,hEval⟩ := normalize_position_test hFP hFK hFT hψs hψK
  obtain ⟨L,hψ⟩ := hψs.lipschitzWith_of_hasCompactSupport hψK (by simp)
  exact ⟨⟨f,G₀,T,F,hT,hf,hfC,hfK,hGc,hGK,hG,hF,ψ,χ,φ,a,ha,hψK,L,hψ,hodd,hχs,hχK,
    fun x => (hχ01 x).2,hφ,hφ01,hφs,hφK,by rw [hEval]; linarith [mul_pos ha hoddPos],hstage⟩⟩

end KineticRiesz.Impl.LaneH.SlowUltra
