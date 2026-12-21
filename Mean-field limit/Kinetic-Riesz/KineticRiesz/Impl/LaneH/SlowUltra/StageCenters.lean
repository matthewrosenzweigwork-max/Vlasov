module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveStage
public import KineticRiesz.Impl.LaneH.CentersBall
public import KineticRiesz.Impl.LaneH.CenterMeas
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

/-- The actual parameter law chosen by the existing averaging proof has bounded
centers and boosts at each fixed stage. This is a stagewise bound, not uniform
over the main limiting choices. -/
def CompactStage.CenterBounded {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) : Prop :=
  ∃ R, 0 ≤ R ∧ ∀ᵐ ϖ ∂A.π, ‖ϖ‖ ≤ R

theorem paramLaw_bound {L : ℕ} (r : ℝ) (c p : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    ∃ R, 0 ≤ R ∧ ∀ᵐ ϖ ∂paramLaw L (restrictDensity r c) (restrictDensity r p) B C₀ R₀,
      ‖ϖ‖ ≤ R := by
  refine ⟨max 0 r,le_max_left _ _,?_⟩
  filter_upwards [paramLaw_ae_centers_mem_ball (L := L) r c (restrictDensity r p) B C₀ R₀,
    paramLaw_ae_boosts_mem_ball (L := L) r (restrictDensity r c) p B C₀ R₀] with ϖ hx hv
  rw [pi_norm_le_iff_of_nonneg (le_max_left _ _)]
  intro j
  rw [Prod.norm_def,max_le_iff]
  exact ⟨(hx j).trans (le_max_right _ _),
    (hv j).trans (le_max_right _ _)⟩

theorem compact_stage_controlled_exists (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ (G₀ : Phase d → ℝ) (U : Phase d → Pos d) (M : ℝ),
      ContDiff ℝ ∞ G₀ ∧ HasCompactSupport G₀ ∧ IsProbDensity G₀ ∧
      Integrable U (densMeas G₀) ∧
      (∀ z ∈ tsupport G₀, ‖U z‖ ≤ M) ∧
      Integrable (fun z => (U z ⟨0,by omega⟩)^2) (densMeas G₀) ∧
      Integrable (fun z => (U z ⟨1,by omega⟩)^2) (densMeas G₀) ∧
      (∫ z, (U z ⟨0,by omega⟩)^2 ∂densMeas G₀) ≠ (∫ z, (U z ⟨1,by omega⟩)^2 ∂densMeas G₀) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ T : CompactStage hd s (fCirc (compactRadial d) (compactRadial d) G₀ U) G₀ k ε, T.CenterBounded := by
  obtain ⟨G,Φ,Up,U,hG,hGc,hGp,-,-,⟨M,hM⟩,-,hU,-,hUi,-,-,hU0,hU1,hUne,hAll⟩ :=
    lem_gavg_literal_v3 d hd s hs hsd
  refine ⟨G 0,U,M,hG,hGc,hGp,hUi,norm_Uminus_le hM hU,hU0,hU1,hUne,?_⟩
  intro k ε hε
  let c := compactRadial d
  let D : ℝ := (1/(d:ℝ) + 1/s)/2
  have hD₀ : 1/(d:ℝ) < 1/s := one_div_lt_one_div_of_lt hs hsd
  have hD : 1/(d:ℝ) < D ∧ D < 1/s := ⟨by dsimp [D]; linarith,by dsimp [D]; linarith⟩
  obtain ⟨hcp,hcr,hcs,hcp0,hcp1⟩ := compactRadial_properties (d := d)
  have hcc : ∀ p ∈ ({c,c} : Set (Pos d → ℝ)), IsProbDens p ∧
      (∀ x y, ‖x‖ = ‖y‖ → p x = p y) ∧
      (false = false → ContDiff ℝ ∞ p ∧ (∀ x, ‖x‖ < 1 → 0 < p x) ∧ ∀ x, 1 ≤ ‖x‖ → p x = 0) ∧
      (false = true → ∃ κ : ℝ, ∀ x, p x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2))) := by
    intro p hp
    have he : p = c := by simpa only [insert_eq_of_mem (mem_singleton c),mem_singleton_iff] using hp
    subst p
    exact ⟨hcp,hcr,fun _ => ⟨hcs,hcp0,hcp1⟩,fun he => Bool.noConfusion he⟩
  obtain ⟨C₀,-,hup,hlo⟩ := hAll false c c hcc D hD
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
  let π := paramLaw L (restrictDensity (restrictRadius false η) c)
    (restrictDensity (restrictRadius false η) c) ((L:ℝ)^(-D)) (C₀ η) (2*restrictRadius false η + 1)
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
  exact ⟨⟨L,ℓ,h,hh,hL₃ L hl₃,π,hπ,b,hb,hbM,K,hK,hKp,hKs,_,hCs,hmean,hblock,hf,hEg,hEM,hL,Real.rpow_pos_of_pos (by exact_mod_cast hL) _,hE⟩,paramLaw_bound _ _ _ _ _ _⟩

theorem positive_stage_controlled_exists (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ (c : Pos d → ℝ) (G₀ : Phase d → ℝ) (U : Phase d → Pos d) (M : ℝ),
      RadialKind true c ∧ (∀ x, 0 < c x) ∧ (∃ C : SchwartzMap (Pos d) ℝ, ⇑C = c) ∧
      ContDiff ℝ ∞ G₀ ∧ HasCompactSupport G₀ ∧ IsProbDensity G₀ ∧
      Integrable U (densMeas G₀) ∧
      (∀ z ∈ tsupport G₀, ‖U z‖ ≤ M) ∧
      Integrable (fun z => (U z ⟨0,by omega⟩)^2) (densMeas G₀) ∧
      Integrable (fun z => (U z ⟨1,by omega⟩)^2) (densMeas G₀) ∧
      (∫ z, (U z ⟨0,by omega⟩)^2 ∂densMeas G₀) ≠ (∫ z, (U z ⟨1,by omega⟩)^2 ∂densMeas G₀) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ T : CompactStage hd s (fCirc c c G₀ U) G₀ k ε, T.CenterBounded := by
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
  exact ⟨⟨L,ℓ,h,hh,hL₃ L hl₃,π,hπ,b,hb,hbM,K,hK,hKp,hKs,_,hCs,hmean,hblock,hf,hEg,hEM,hL,Real.rpow_pos_of_pos (by exact_mod_cast hL) _,hE⟩,paramLaw_bound _ _ _ _ _ _⟩


end KineticRiesz.Impl.LaneH.SlowUltra
