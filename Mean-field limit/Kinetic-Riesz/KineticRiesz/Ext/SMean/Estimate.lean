module
public import KineticRiesz.Ext.SMean.Integrate
public import KineticRiesz.Ext.KRTight.Minkowski
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.LemPairAux

theorem projected_mean {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {α : ℝ} (hα : 1 + s ≤ α) (hαx : α < ((d : ℝ) + 1) / 2)
    {β h₀ : ℝ} (hβ0 : 0 < β) (hβ : β < (d : ℝ) + 1 - 2 * α) (hh₀ : 0 < h₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ r₀ → ∀ t : Icc (0 : ℝ) T,
        let r : ℝ := (1 / 2 : ℝ) ^ n
        let h : ℝ := h₀ * r ^ β
        let mr : ℝ := r ^ (((d : ℝ) + 1) / 2 - α) * Real.sqrt h
        let μ : Measure (Phase d) := densMeas (f t)
        let b := centerSecond (f t) (scoreFreeB K χ Zf r h t)
        eLpNorm (Function.uncurry (cutoffMean μ (kick K (f t) b))) 2 (μ.prod μ) ≤ ENNReal.ofReal (C * mr) := by
  have hχ' := to_sec2 hχ
  obtain ⟨L,Cw,Me,M1,Pd,hctl⟩ := exists_control hd hK2 hs hKb hr hw hf hsol hZ
  obtain ⟨r₀,hr₀,hsm⟩ := small_window L hh₀ hβ0
  obtain ⟨M,hM,hkern⟩ := kr_bounds hd hs hK2 hKb hχ'
  obtain ⟨V,hV,hg⟩ := drift_grad_bound hd hK2 hs hKb hr hw hsol
  obtain ⟨r₁,hr₁,C,hpair⟩ := sf14_scoreFreePair hd hK2 hs hKb hr hw hf hT hsol hZ hχ hα hαx hβ0 hβ hh₀
  obtain ⟨Cp,hp⟩ := hpair (3/2) (by constructor <;> norm_num)
  refine ⟨min r₀ r₁,lt_min hr₀ hr₁,V * max C 0,?_⟩
  intro n hn t r h mr μ b
  have hn₁ := hn.trans (min_le_right _ _)
  have hn₀ := hn.trans (min_le_left _ _)
  have hr0 : 0 < r := by unfold r; positivity
  have hh : 0 < h := by unfold h; positivity
  have hmr : 0 ≤ mr := by unfold mr; positivity
  obtain ⟨hr2,hh1,hsmall⟩ := hsm r hr0 hn₀
  have W : Window K χ f Zf L t h :=
    ⟨hχ',as_pair hχ' hZ _ _,
      fun u hu => (hctl t).force u ⟨(le_max_right _ _).trans hu.1,hu.2.trans t.2.2⟩,
      by simpa [h] using hsmall,hh,hh1⟩
  have hpr : IsProbabilityMeasure (densMeas (f t)) :=
    Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol t.2
  have hρ := Impl.LaneE.Criterion.isProbDensity_of_continuous
    (hsol.regular _ t.2).1.continuous (hsol.nonneg _ t.2) hpr
  obtain ⟨hub,hlip⟩ := hkern r hr0 hr2
  have hLr : 0 ≤ M*r^(-(2+s)) := by positivity
  have htc : Continuous (taper t h) := by unfold taper; fun_prop
  have htb := taper_bound t hh
  obtain ⟨LB,hLB⟩ := W.timed_lip hK2 hr0 htc htb hLr hlip
  have hBB := W.timed_bounded htb hub
  obtain ⟨hl,hb,hcent⟩ := center_regular hρ hLB hBB
  obtain ⟨hi,hm,hv,hdr⟩ := hg t t.2 hρ
  have he := projected_identity hρ (hsol.regular t t.2).1 hi hl hb hcent
    (fun z => (hv z).1) hdr
  refine le_trans (le_of_eq (eLpNorm_congr_ae he)) ?_
  rw [mul_assoc V]
  have : IsProbabilityMeasure μ := hpr
  refine mean_l2 b _ hl.continuous.measurable hm hV (by positivity) hv (fun y => ?_)
  have hrow := ((hp n hn₁ t).2.2.2.2.2.2.1 y).1
  exact le_trans le_add_self (hrow.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hmr)))
#print axioms projected_mean
end KineticRiesz.Pro.Tagged
