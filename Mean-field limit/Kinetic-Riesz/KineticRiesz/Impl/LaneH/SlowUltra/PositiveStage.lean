module
public import KineticRiesz.Impl.LaneH.SlowUltra.GavgStage
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveLog
public import KineticRiesz.Impl.LaneH.SlowUltra.MomentWeak
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction
variable {d : ℕ}

/-- One fixed positive Schwartz target supplies the simultaneous block and energy
budgets for every stage. Endpoint continuum data are still compactly supported. -/
theorem positive_stage_exists (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ (c : Pos d → ℝ) (G₀ : Phase d → ℝ) (U : Phase d → Pos d) (M : ℝ),
      RadialKind true c ∧ (∀ x, 0 < c x) ∧ (∃ C : SchwartzMap (Pos d) ℝ, ⇑C = c) ∧
      ContDiff ℝ ∞ G₀ ∧ HasCompactSupport G₀ ∧ IsProbDensity G₀ ∧
      Integrable U (densMeas G₀) ∧
      (∀ z ∈ tsupport G₀, ‖U z‖ ≤ M) ∧
      Integrable (fun z => (U z ⟨0,by omega⟩)^2) (densMeas G₀) ∧
      Integrable (fun z => (U z ⟨1,by omega⟩)^2) (densMeas G₀) ∧
      (∫ z, (U z ⟨0,by omega⟩)^2 ∂densMeas G₀) ≠ (∫ z, (U z ⟨1,by omega⟩)^2 ∂densMeas G₀) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
        Nonempty (CompactStage hd s (fCirc c c G₀ U) G₀ k ε) := by
  obtain ⟨G,Φ,Up,U,hG,hGc,hGp,-,-,⟨M,hM⟩,-,hU,-,hUi,-,-,hU0,hU1,hUne,hAll⟩ :=
    lem_gavg_literal_v3 d hd s hs hsd
  obtain ⟨c,hc,hcp,hcS⟩ := positiveRadial_exists d
  refine ⟨c,G 0,U,M,hc,hcp,hcS,hG,hGc,hGp,hUi,norm_Uminus_le hM hU,hU0,hU1,hUne,?_⟩
  intro k ε hε
  let D : ℝ := (1/(d:ℝ) + 1/s)/2
  have hD₀ : 1/(d:ℝ) < 1/s := one_div_lt_one_div_of_lt hs hsd
  have hD : 1/(d:ℝ) < D ∧ D < 1/s := ⟨by dsimp [D]; linarith,by dsimp [D]; linarith⟩
  have hcc : ∀ p ∈ ({c,c} : Set (Pos d → ℝ)), RadialKind true p := by
    intro p hp
    have he : p = c := by simpa only [insert_eq_of_mem (mem_singleton c),mem_singleton_iff] using hp
    subst p
    exact hc
  obtain ⟨C₀,-,hup,hlo⟩ := hAll true c c hcc D hD
  obtain ⟨η₀,hη₀,hlo⟩ := hlo k ε hε
  let η : ℝ := min η₀ 1 / 2
  have hη : 0 < η := half_pos (lt_min hη₀ one_pos)
  have hη₁ : η < 1 := by dsimp [η]; linarith [min_le_right η₀ (1:ℝ)]
  have hη₂ : η < η₀ := by dsimp [η]; linarith [min_le_left η₀ (1:ℝ)]
  obtain ⟨K,hK,hKp,A₁,hA₁,hup⟩ := hup η hη hη₁
  obtain ⟨A₂,hA₂,hlo⟩ := hlo η hη hη₂
  let A := max A₁ A₂
  have hA : 0 < A := (zero_lt_one.trans hA₁).trans_le (le_max_left _ _)
  obtain ⟨C,L₁,hup⟩ := hup A (le_max_left _ _)
  obtain ⟨L₂,hlo⟩ := hlo A (le_max_right _ _)
  have hlim : Tendsto (fun n : ℕ => A * (n:ℝ)^(-1/s)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < 1/s by positivity)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero,neg_div] using hp.const_mul A
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hε))
  let L := max 1 (max L₁ (max L₂ L₃))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hl₁ : L₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hl₂ : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right L₁ _).trans (le_max_right _ _))
  have hl₃ : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right L₁ _).trans (le_max_right _ _))
  let ℓ : ℝ := (L : ℝ)^(-1/s)
  let h := A*ℓ
  have hh : 0 < h := mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast hL) _)
  let π := paramLaw L (restrictDensity (restrictRadius true η) c)
    (restrictDensity (restrictRadius true η) c) ((L:ℝ)^(-D)) (C₀ η) (2*restrictRadius true η + 1)
  have hUP := hup L hl₁
  have hLO := hlo L hl₂
  dsimp only at hUP hLO
  obtain ⟨hπ,a,ha,haM,haK,haC⟩ := hUP
  obtain ⟨_,b,hb,hbM,hf,hEg,hEM,_,hmean,hblock,hE⟩ := hLO
  let pl := π.prod (ProbabilityTheory.uniformOn (univ : Set Bool))
  have he := endpoint_families_eq π hh.le ha hb
  have hKs : ∀ᵐ ϖ ∂π, tsupport (b ϖ (-h)) ⊆ K ∧ tsupport (fun z => b ϖ h (swapPhase hd z)) ⊆ K := by
    filter_upwards [he,haK] with ϖ hE hK
    rwa [← hE.1,← hE.2]
  have hCs : ∀ᵐ ϖ ∂π, ∀ z,
      b ϖ (-h) z ≤ (C*(L:ℝ)^((d:ℝ)/s-1)) * fCirc c c (G 0) U z ∧
      b ϖ h (swapPhase hd z) ≤ (C*(L:ℝ)^((d:ℝ)/s-1)) * fCirc c c (G 0) U z := by
    filter_upwards [he,haC] with ϖ hE hC
    rwa [← hE.1,← hE.2]
  exact ⟨⟨L,ℓ,h,hh,hL₃ L hl₃,π,hπ,b,hb,hbM,K,hK,hKp,hKs,_,hCs,hmean,hblock,hf,hEg,hEM,hL,Real.rpow_pos_of_pos (by exact_mod_cast hL) _,hE⟩⟩

/-- Cross entropy against the exact positive packet target converges for the
actual endpoint marginals once their second moments are controlled. -/
theorem positive_endpoint_log_cross {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hM : 0 ≤ M) (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M)
    (hc : RadialKind true c) (hp : RadialKind true p)
    (hpc : ∀ x, 0 < c x) (hpp : ∀ x, 0 < p x)
    (hSc : ∃ C : SchwartzMap (Pos d) ℝ, ⇑C = c) (hSp : ∃ P : SchwartzMap (Pos d) ℝ, ⇑P = p)
    {μ : ℕ → Measure (Phase d)} {ν : Measure (Phase d)}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hWeak : ∀ F : Phase d →ᵇ ℝ, Tendsto (fun n => ∫ x, F x ∂(μ n)) atTop (𝓝 (∫ x, F x ∂ν)))
    {B : ℝ} (hB : 0 ≤ B)
    (hμI : ∀ n, Integrable (fun x : Phase d => ‖x‖^2) (μ n))
    (hνI : Integrable (fun x : Phase d => ‖x‖^2) ν)
    (hμ : ∀ n, (∫ x, ‖x‖^2 ∂(μ n)) ≤ B)
    (hν : (∫ x, ‖x‖^2 ∂ν) ≤ B) :
    Tendsto (fun n => ∫ x, Real.log (fCirc c p G₀ U x) ∂(μ n)) atTop
      (𝓝 (∫ x, Real.log (fCirc c p G₀ U x) ∂ν)) := by
  obtain ⟨_,hpos,F,rflF⟩ := fCirc_positive_schwartz hG hGm hU hM hUb hc.1 hp.1 hpc hpp hSc hSp
  obtain ⟨C,hC,hb⟩ := fCirc_log_linear hG hGm hU hM hUb hc hp hpc hpp
  have hcont : Continuous (fCirc c p G₀ U) := by rw [← rflF]; exact F.continuous
  exact narrow_linearGrowth hWeak hC.le hB (hcont.log (fun x => (hpos x).ne')) hb hμI hνI hμ hν

end KineticRiesz.Impl.LaneH.SlowUltra
