module
public import KineticRiesz.Pro.CorEqualUniform
public import KineticRiesz.Pro.CorEqualSurvivalDerivative
public import KineticRiesz.Pro.CorEqualClass
public import KineticRiesz.Pro.CorEqualProb
public import KineticRiesz.Pro.ClassStopChoices

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClassStab

variable {d q : ℕ} {hq : 2*q ≤ d} {s β A T Tst c₀ : ℝ}
variable {f₀ h : Phase d → ℝ} {ζ : Pos d → ℝ}

theorem ordinary_survival (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hq0 : 0 < q)
    (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (hA : 2 / (((d-q:ℕ):ℝ)-1) < A) (hAβ : A < β)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T) (hTT : T < Tst)
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ) :
    ∃ Kx : Set (Pos d), ∃ δ : ℝ, IsCompact Kx ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        OrdinarySurvival s hq β A Kx δ T Tst f₀ ζ l γ := by
  have hTm := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  have hp' : (2:ℝ) ≤ (d-q:ℕ) := by exact_mod_cast hp
  have hA0 : 0 < A := (div_pos (by norm_num : (0:ℝ) < 2) (by linarith : 0 < ((d-q:ℕ):ℝ)-1)).trans hA
  obtain ⟨B₀,hB₀,hB₀a,hΔ⟩ := stop_scale d q s hp horb
  obtain ⟨χ,hχ,hχ0,hχ1⟩ := stop_cutoff
  obtain ⟨ξ₀,H₁,b₁,hξ₀,hb₁,h₁⟩ :=
    exact_uniform_error_all (A' := A) (A'' := A) hd hs0 hs hp horb hq0 hβ hrate hAβ
      hb hT hTT hTst hζ χ hχ hχ0 hχ1 hB₀ hΔ
  obtain ⟨H₂,b₂,hb₂,h₂⟩ := exact_tc8 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c₀ h hb
    T hTm hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H₃,b₃,hb₃,h₃⟩ := exact_surv_deriv_eventually (A' := A) (A'' := A) hd hs0 hs hq0 hp horb
    hβ hrate hA0 hb hT hTT hTst hζ χ hχ hχ0 hχ1 B₀
  let a := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
  have ha : 0 < a := by
    unfold a orbitExcess
    linarith [le_max_right (s+1-((d:ℝ)+q)/2) (0:ℝ)]
  let ξ := min ξ₀ ((1/(2*a))*((1/4 - orbitExcess d q s)/2))
  have hξ : 0 < ξ := lt_min hξ₀ (mul_pos (by positivity) (half_pos (sub_pos.mpr horb)))
  let B := correctionExp a s A B₀
  have hB : 0 ≤ B := by unfold B correctionExp; positivity
  have hpow : A*(s+1)+1+1 ≤ B-2 := by
    unfold B correctionExp
    linarith [mul_pos hB₀ (show 0 < a+1 by positivity)]
  let bst := min b₁ (min b₂ b₃)
  have hbst : 0 < bst := by unfold bst; positivity
  obtain ⟨φ,φfar,hφ⟩ := exists_dyadicPartition bst hbst
  obtain ⟨Kx,δ,Rb,M,hKx,hδ,hR,hM,hdata⟩ :=
    exact_flow_data hd hs0 hs hq0 hβ hrate hb hT hTT.le hTst hζ hA0.le
  have hdat := hdata.mono (fun _ h Ψ hΨ => (h.2 Ψ hΨ).1)
  have hgap := hdata.mono (fun _ h Ψ hΨ => (h.2 Ψ hΨ).2)
  refine ⟨Kx,δ,hKx,hδ,solve_ordinary_stop hd hs0 hs hp hA hb hT hTT.le hζ hδ hR hM hdat hgap
    (H₀ := max H₁ (max H₂ H₃)) hB hpow hξ ?_⟩
  intro H hH' hH K hK
  obtain ⟨hH₁,hH'⟩ := max_le_iff.mp hH'
  obtain ⟨hH₂,hH₃⟩ := max_le_iff.mp hH'
  have hb₂' : bst ≤ b₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hb₃' : bst ≤ b₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₀,hr₀,h₈⟩ := h₂ H hH₂ bst hbst hb₂' φ φfar hφ B₀ K hB₀ hB₀a hK
  obtain ⟨D,L,ε,hD,hε,herr⟩ := h₁ H hH₁ hH bst hbst (min_le_left _ _) φ φfar hφ r₀ hr₀
  obtain ⟨c,C,hc,hC,hev⟩ := h₈ D L ε ξ hD hε (min_le_right _ _)
  have hdv := h₃ H hH₃ bst hbst hb₃' φ φfar hφ
  refine ⟨c,C,hc,hC,fun l => ?_⟩
  filter_upwards [hev,hdv,herr,eventually_ge_atTop (1:ℕ)] with N h8 hder herr' hn'
  refine ⟨h8.1,?_⟩
  intro Ψ hΨ hlg hlg'
  obtain ⟨S,hS,he⟩ := herr' Ψ hΨ
  obtain ⟨hQ,hQ'⟩ := hder Ψ hΨ S (fun k hk => (hS k hk).1)
  refine ⟨_,_,hQ,hQ',?_⟩
  intro t ht
  exact h8.2 Ψ hΨ t ht S hS _ _ ((he t ht).relax (min_le_left _ _) hD.le (by exact_mod_cast hn')) _ hlg hlg'

theorem exact_equal_paths_tracking (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hq0 : 0 < q)
    (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (hA : 2 / (((d-q:ℕ):ℝ)-1) < A) (hAβ : A < β)
    {R θ : ℝ} (hR : 0 < R) (hRθ : R < θ)
    (h2 : d-q = 2 → (1+A*orbitExcess d q s)/2 < R)
    (h3 : 3 ≤ d-q → (1+orbitExcess d q s)/((d-q:ℕ):ℝ) < R)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s f₀)
    (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ T Φ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P : (n : ℕ) → Measure (DataSp d q n (side β n q)),
      AdmData hq θ id (fun n => side β n q) P →
      LikeCond f₀ κ id (fun n => side β n q) P →
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => arrayLaw hq (count β q n) (P n)
        {Z | ε ≤ avgError s T Φ Z}) atTop (𝓝 0)) ∧ ClassPaths s hq β T f₀ hΦ P := by
  have hp' : (2:ℝ) ≤ (d-q:ℕ) := by exact_mod_cast hp
  have hA0 : 0 < A := (div_pos (by norm_num : (0:ℝ) < 2) (by linarith : 0 < ((d-q:ℕ):ℝ)-1)).trans hA
  obtain ⟨⟨U,hTU,hU,ζ,hζ⟩,_⟩ := exact_dyad_est d q s hd hs0 hs hq hp horb
    hq0 hβ hrate f₀ c₀ h hb T hmax hT.le
  obtain ⟨Kx,δ,hKx,hδ,hStop⟩ := ordinary_survival hd hs0 hs hp horb hq0 hβ hrate hA hAβ
    hb hT.le hTU hU hζ
  exact equal_control_full_of_stop hd hs0 hs hp horb hq0 hβ hrate hAβ hA0 hR hRθ h2 h3
    hb hT hTU.le hU hΦ hζ hKx hδ hStop

theorem exact_equal_paths_positive (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hq0 : 0 < q)
    (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (hA : 2 / (((d-q:ℕ):ℝ)-1) < A) (hAβ : A < β)
    {R θ : ℝ} (hR : 0 < R) (hRθ : R < θ)
    (h2 : d-q = 2 → (1+A*orbitExcess d q s)/2 < R)
    (h3 : 3 ≤ d-q → (1+orbitExcess d q s)/((d-q:ℕ):ℝ) < R)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s f₀)
    (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ T Φ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P : (n : ℕ) → Measure (DataSp d q n (side β n q)),
      AdmData hq θ id (fun n => side β n q) P →
      LikeCond f₀ κ id (fun n => side β n q) P → ClassPaths s hq β T f₀ hΦ P := by
  obtain ⟨κ,hκ,hl⟩ := exact_equal_paths_tracking hd hs0 hs hp horb hq0 hβ hrate hA hAβ hR hRθ h2 h3 hb hT hmax Φ hΦ
  exact ⟨κ,hκ,fun P ha hL => (hl P ha hL).2⟩

end KineticRiesz.Pro.EqualGrid
