module
public import KineticRiesz.Pro.ClassSurvivalDerivative
public import KineticRiesz.Pro.CorEqualQRateEv
public import KineticRiesz.Pro.CorEqualSurvivalData
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Pro.Est
variable {d n q N : ℕ} {hq : 2*q ≤ d}
variable {T Tst s c₀ β A A' A'' : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}

theorem exact_surv_deriv_eventually (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : 0 < q)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) (hA : 0 < A)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) (B₀ : ℝ) :
    let a := ((d-q : ℕ) : ℝ)/2 + orbitExcess d q s
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ (S : Finset ℕ),
      (∀ k ∈ S, (N : ℝ)^(-B₀) ≤ bst/2^k) →
      ContinuousOn (Function.uncurry (repCorrection s hq f₀ h χ H φ (count β q N) (side β N q) Ψ bst S)) (Icc 0 T ×ˢ univ) ∧
      SurvivalDerivative s hq f₀ h ζ (count β q N) (side β N q) Ψ ∅ ∅ T H A A' A'' (A*(s+1)+1)
        (correctionExp a s A B₀) (repCorrection s hq f₀ h χ H φ (count β q N) (side β N q) Ψ bst S)
        (residualMagnitude s hq f₀ h χ H φ (count β q N) (side β N q) Ψ bst ζ ∅ S) := by
  obtain ⟨H₀,b₀,hb₀,hdv⟩ := exact_q_deriv_eventually d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c₀ h hb T ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) hT Tst hTT hTst ζ hζ (hT.trans hTT.le) χ hχ hχ0 hχ1 B₀
  obtain ⟨_,_,_,_,_,_,_,_,hdat⟩ := exact_survival_data d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c₀ h hb T ((ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst) Tst hTT hTst ζ hζ hT
  have hgap : 0 < Tst-T := sub_pos.mpr hTT
  intro a
  refine ⟨max H₀ 1,min b₀ (min (1/2) ((Tst-T)^2)), by positivity, ?_⟩
  intro H hH bst hbst hbb φ φfar hφ
  obtain ⟨hH',hH1⟩ := max_le_iff.mp hH
  obtain ⟨hbb',hbb''⟩ := le_min_iff.mp hbb
  obtain ⟨hb1,hb2⟩ := le_min_iff.mp hbb''
  have hwin : T + Real.sqrt bst ≤ Tst := by
    linarith [Real.sqrt_le_iff.mpr ⟨hgap.le,hb2⟩]
  have hn : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  have hd' : 1 ≤ d := by omega
  have hs' : s+1 < (d:ℝ) := by linarith
  filter_upwards [hdv H hH' bst hbst hbb' φ φfar hφ, hdat, hn.eventually (eventually_gt_atTop 1)]
    with N hN hN' hn'
  intro Ψ hΨ S hS
  refine ⟨continuous_repCorrection hd' hs0 hs' hb hζ hΨ (hN' Ψ hΨ) hχ.continuous hχ0
    (by linarith) hbst hφ hT hwin S,?_⟩
  intro t ht X hx hode hdiff
  let acc := accR s hq (count β q N) (side β N q) ∅ (fun i => (X t i).1)
  have he : correctionExp a s A B₀ - 2 = 3+B₀*(a+1)+(A*(s+1)+1) := by unfold correctionExp; ring
  obtain ⟨v,hv,hv'⟩ := (hN Ψ hΨ).2 S hS t ht X acc hode hx.2.1 (A*(s+1)+1)
    (by positivity) hdiff
  refine ⟨⟨v,hv,by rw [he]; exact hv'⟩,?_⟩
  have hscale (k : ℕ) : 0 < bst/2^k ∧ bst/2^k ≤ 1/2 ∧ T + Real.sqrt (bst/2^k) ≤ Tst := by
    have hk : bst/2^k ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
    exact ⟨by positivity,hk.trans hb1,(add_le_add le_rfl (Real.sqrt_le_sqrt hk)).trans hwin⟩
  have hcut (i) : χ (H * Real.log N * h (Ψ i t 0 (X t i))) = 1 := by
    have hh : 0 < H * Real.log N := mul_pos (by linarith) (Real.log_pos (by exact_mod_cast hn'))
    exact hχ1 _ (by rw [mul_comm]; exact ((div_lt_iff₀ hh).mp (hx.1 i)).le)
  have hD := log_q_deriv hd' hs0 hs' hb hζ hΨ (hN Ψ hΨ).1 hχ.continuous hχ0 (by linarith)
    (hφ.1.of_le (by norm_num)) hφ.2.1 S (fun k => bst/2^k) (fun k _ => hscale k)
    (Ioo_subset_Icc_self ht) (Y := X) (a := acc) hode hx.2.1 hTT.le hcut
  exact ⟨_,hD.hasDerivAt (Icc_mem_nhds ht.1 ht.2),le_rfl⟩


end KineticRiesz.Pro.EqualGrid
