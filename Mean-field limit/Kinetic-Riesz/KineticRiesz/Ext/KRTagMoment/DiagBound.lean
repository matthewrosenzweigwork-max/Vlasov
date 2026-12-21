module
public import KineticRiesz.Ext.KRTagMoment.Repeated
public import KineticRiesz.Ext.KRTagMoment.Diagonal
public import KineticRiesz.Ext.KRTagMoment.Visit
public import KineticRiesz.Ext.SF14.ScoreFree
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Pro.MainC KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Fluct
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Z : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {L : ℝ≥0} {C : ℝ≥0∞} {α δ : ℝ}


open KineticRiesz.Impl.LaneE.Criterion

theorem diag_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Z)
    (hχ : KineticRiesz.Fluct.IsRadialCutoff χ)
    (hα : 1 + s ≤ α) (hαx : α < ((d : ℝ) + 1) / 2)
    {β h₀ : ℝ} (hβ0 : 0 < β) (hh₀ : 0 < h₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ r ∈ Ioc (0:ℝ) r₀, ∀ t : Icc (0:ℝ) T,
        let h := h₀ * r^β
        let b := centerSecond (f t) (scoreFreeB K χ Z r h t)
        let μ := densMeas (f t)
        AEStronglyMeasurable (Function.uncurry (diag K (f t) b)) (μ.prod μ) ∧
        ∫⁻ q, ‖diag K (f t) b q.1 q.2‖ₑ ∂μ.prod μ ≤
          B * ENNReal.ofReal (r^((d:ℝ)-2*α-1/100)) := by
  have hχ' := to_sec2 hχ
  obtain ⟨L,Cw,Me,M1,Pd,hctl⟩ := exists_control hd hK2 hs hKb hr hw hf hsol hZ
  obtain ⟨r₀,hr₀,hsm⟩ := small_window L hh₀ hβ0
  obtain ⟨M,hM,hkern⟩ := kr_bounds hd hs hK2 hKb hχ'
  obtain ⟨CF,hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ha : 1 ≤ α := by linarith
  have had : α < d := by linarith
  let c := |CK|+‖K 0‖+CF+1
  obtain ⟨C,hC,hk⟩ := decay_of_envelope (by omega : 1 ≤ d) (by linarith : 0 ≤ α)
    had (ENNReal.ofReal_ne_top (r:=c))
  obtain ⟨B,hB,hraw⟩ := raw_row_scale (K:=K) (χ:=χ) (f:=f) (Z:=Z) (L:=L)
    hd ha (show (1:ℝ)/100 ∈ Ioc 0 1 by norm_num) hC Cw Me M1 hM hα
  obtain ⟨V,hV,hforce⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ
    (p:=1) le_rfl (by linarith)
  refine ⟨r₀,hr₀,B+B*ENNReal.ofReal V,by finiteness,?_⟩
  intro r hr' t h b μ
  have hr0 := hr'.1
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨hr2,hh1,hsmall⟩ := hsm r hr0 hr'.2
  have W : Window K χ f Z L t h :=
    ⟨hχ',as_pair hχ' hZ _ _,
      fun u hu => (hctl t).force u ⟨(le_max_right _ _).trans hu.1,hu.2.trans t.2.2⟩,
      by simpa [h] using hsmall,hh,hh1⟩
  have hpr : IsProbabilityMeasure (densMeas (f t)) :=
    isProbabilityMeasure_densMeas_sol hf hsol t.2
  have hρ := isProbDensity_of_continuous
    (hsol.regular _ t.2).1.continuous (hsol.nonneg _ t.2) hpr
  obtain ⟨hub,hlip⟩ := hkern r hr0 hr2
  have hLr : 0 ≤ M*r^(-(2+s)) := by positivity
  have htc : Continuous (taper t h) := by unfold taper; fun_prop
  have htb := taper_bound t hh
  obtain ⟨LB,hLB⟩ := W.timed_lip hK2 hr0 htc htb hLr hlip
  have hBB := W.timed_bounded htb hub
  have hKm := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfm := KineticRiesz.Pro.MainC.measurable_force (hsol.regular t t.2).1.continuous.measurable hKm
  have hdm : Measurable (Function.uncurry (drift K (f t))) := by
    unfold Function.uncurry drift; fun_prop
  let J := fun q : Phase d × Phase d => radialCap c α q.2.1 q.1.1
  have hJ : Measurable J := by unfold J radialCap; fun_prop
  have h1 : ∀ q, 1 ≤ J q := by
    intro q
    have hc : 1 ≤ c := le_add_of_nonneg_left (by positivity)
    have hE : 1 ≤ ENNReal.ofReal c := ENNReal.one_le_ofReal.mpr hc
    exact hE.trans (le_mul_of_one_le_right' (le_add_right le_rfl))
  have hfb (x) : ‖vlasovForce K (f t) x‖ ≤ CF := ((hCF t t.2).2.1 x).1
  have hJ' (x y : Phase d) : ‖drift K (f t) x y‖ₑ ≤ J (x,y) :=
    (radial_bound hd hs hKb hα hfb x y).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) _)
  have hpair (x y : Phase d) : ‖(drift K (f t) x y,drift K (f t) y x)‖ₑ ≤ J (x,y) := by
    have he : J (y,x) = J (x,y) := by unfold J radialCap; rw [norm_sub_rev]
    rw [← ofReal_norm,Prod.norm_def]
    rcases le_total ‖drift K (f t) x y‖ ‖drift K (f t) y x‖ with h|h
    · rw [max_eq_right h,ofReal_norm,← he]; exact hJ' _ _
    · rw [max_eq_left h,ofReal_norm]; exact hJ' _ _
  have hmom : ∀ x, ∫⁻ y, ‖drift K (f t) x y‖ₑ ∂densMeas (f t) ≤ ENNReal.ofReal V :=
    fun x => by simpa only [densMeas,drift,ENNReal.rpow_one,KineticRiesz.LaneC.Sec2.densAt] using (hforce t t.2 x.1)
  have hc (y : Phase d) : ∫⁻ x, J (x,y) *
      ‖velPairFDeriv (scoreFreeB K χ Z r h t) x y‖ₑ ∂densMeas (f t) ≤
      B * ENNReal.ofReal (r^((d:ℝ)-2*α-1/100)) := by
    refine hraw W (hctl t) hr0 hr2 y (radialCap c α y.1) ?_ ?_
      (fun q => ‖velPairFDeriv (scoreFreeB K χ Z r h t) q.1 q.2‖ₑ) (W.deriv_pt hK2 hr0 hLr hlip)
    · exact hk _ _ (by unfold radialCap; fun_prop) (fun _ => le_rfl)
    · intro x; unfold radialCap; finiteness
  obtain ⟨hm,he⟩ := diag_raw_cost hρ hdm (scoreFreeB K χ Z r h t) hLB hBB J hJ h1 hpair
    ENNReal.ofReal_ne_top hmom hc
  refine ⟨hm,he.trans_eq ?_⟩
  ring

#print axioms diag_bound
end KineticRiesz.Pro.Tagged
