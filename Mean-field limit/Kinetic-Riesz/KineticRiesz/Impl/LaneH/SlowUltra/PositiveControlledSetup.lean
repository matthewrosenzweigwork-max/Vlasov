module
public import KineticRiesz.Impl.LaneH.SlowUltra.StageCenters
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveTargetTest
public import KineticRiesz.Impl.LaneH.SlowUltra.NormalizePositive
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactSetup

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneH
open KineticRiesz.Impl.LaneD
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

structure PreparedPositiveControlled (d : ℕ) (hd : 2 ≤ d) (s : ℝ) where
  f : Phase d → ℝ
  G₀ : Phase d → ℝ
  T : ℝ
  F : ℝ → Phase d → ℝ
  hT : 0 < T
  hf : IsProbDensity f
  hfC : ContDiff ℝ ∞ f
  hfS : ∃ G : SchwartzMap (Phase d) ℝ, ⇑G = f
  hfPos : ∀ z, 0 < f z
  hflog : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖)
  hGC : ContDiff ℝ ∞ G₀
  hGK : HasCompactSupport G₀
  hG : IsProbDensity G₀
  hF : IsUniqueSmoothSol s f 0 T F
  φ : Pos d → ℝ
  L : ℝ≥0
  hL : LipschitzWith L φ
  hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1
  hφPair : ∀ x, φ x + φ (swapFirstTwo hd x) ≤ 1
  hφs : ContDiff ℝ ∞ φ
  hφK : HasCompactSupport φ
  hGap : 1/2 < ∫ z, φ z.1 * F T z
  stages : ∀ k ε, 0 < ε → ∃ A : CompactStage hd s f G₀ k ε, A.CenterBounded

theorem preparedPositiveControlled_exists (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    Nonempty (PreparedPositiveControlled d hd s) := by
  obtain ⟨c,G₀,U,M,hc,hcp,hcS,hGc,hGK,hG,hU,hUb,_,_,hAn,hstage⟩ := positive_stage_controlled_exists hd hs hsd
  let f := fCirc c c G₀ U
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hUb' : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M' := fun z hz => (hUb z hz).trans (le_max_left _ _)
  have hGm := hGc.continuous.measurable
  obtain ⟨hf,hfPos,G,hG'⟩ := fCirc_positive_schwartz hG hGm hU.aemeasurable hM' hUb'
    hc.1 hc.1 hcp hcp hcS hcS
  have hfC : ContDiff ℝ ∞ f := by change ContDiff ℝ ∞ (fCirc c c G₀ U); rw [← hG']; exact G.smooth ⊤
  have hfLog : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖) := by
    obtain ⟨C,hC,hCl⟩ := fCirc_log_linear hG hGm hU.aemeasurable hM' hUb' hc hc hcp hcp
    exact ⟨C,hC.le,hCl⟩
  obtain ⟨P,hP⟩ := hcS
  have hPp : IsProbDens ⇑P := by rw [hP]; exact hc.1
  have hpr (x y : Pos d) (hxy : ‖x‖ = ‖y‖) : P x = P y := by rw [hP]; exact hc.2.1 x y hxy
  have hFc : ⇑G = fCirc c P G₀ U := by rw [hP]; exact hG'
  have hpf : IsProbDensity (fCirc c P G₀ U) := by rw [hP]; exact hf
  obtain ⟨T,F,ψ,hT,hF,hψs,hψK,hodd,hoddPos⟩ := fCirc_positive_odd_test_schwartz hd hs hsd P hc.1 hPp
    hc.2.1 hpr hG hGm hU.aemeasurable hUb hAn hpf G hFc
  rw [hP] at hF
  have hFP := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hf hT le_rfl hT.le hF.1 T ⟨hT.le,le_rfl⟩
  obtain ⟨φ,χ,a,δ,ha,hδ,hφs,hφK,hφ01,_,_,hχ01,hφ,hgap⟩ :=
    normalize_positive_position_test hFP hψs hψK hoddPos
  obtain ⟨L,hL⟩ := hφs.lipschitzWith_of_hasCompactSupport hφK (by simp)
  have hPair (x : Pos d) : φ x + φ (swapFirstTwo hd x) ≤ 1 := by
    rw [hφ]
    dsimp only
    rw [hodd]
    linarith [(hχ01 x).2,(hχ01 (swapFirstTwo hd x)).2]
  exact ⟨⟨f,G₀,T,F,hT,hf,hfC,⟨G,hG'⟩,hfPos,hfLog,hGc,hGK,hG,hF,φ,L,hL,hφ01,hPair,hφs,hφK,
    (lt_add_of_pos_right _ hδ).trans_le hgap,hstage⟩⟩

end KineticRiesz.Impl.LaneH.SlowUltra
