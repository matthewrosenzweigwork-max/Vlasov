module
public import KineticRiesz.Ext.SF14.Rows
public import KineticRiesz.Ext.SF14.Lip
public import KineticRiesz.Ext.SF14.Derivative
public import KineticRiesz.Ext.SF14Center.Estimate
public import KineticRiesz.Ext.SF14Center.Velocity
public import KineticRiesz.Ext.KRTight.RowA
public import KineticRiesz.Ext.KRTagged.Control
public import KineticRiesz.Ext.KRTagged.Small
public import KineticRiesz.Frozen.LaneE.IsRadialCutoff
public import KineticRiesz.Impl.LaneE.CriterionNormalizationTV
public import KineticRiesz.Impl.LaneC.ShiftsGoodChernoff

/-! Score-free pair estimates for tagged particles, manuscript lines 3512–3537. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.LemPairAux

theorem Pro.SF.to_sec2 {d : ℕ} {χ : Pos d → ℝ} (hχ : Fluct.IsRadialCutoff χ) :
    LaneC.Sec2.IsRadialCutoff χ := by
  obtain ⟨h,⟨g,hg,he⟩,h1,h2⟩ := hχ
  exact ⟨h,fun x y hx => by rw [he x,he y,hx],
    fun x y hxy => by
      rw [he x,he y]
      exact hg (norm_nonneg x) (norm_nonneg y) hxy,
    fun x hx => h1 x hx.le,h2⟩

theorem Pro.SF.scale8 {A B : ℝ≥0∞} {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m)
    (ha : A ≤ 4 * ENNReal.ofReal (C*m)) (hb : B ≤ 4 * ENNReal.ofReal (C*m)) :
    A + B ≤ ENNReal.ofReal (8*C*m) := by
  refine le_trans (add_le_add ha hb) (le_of_eq ?_)
  rw [show 8*C*m = 8*(C*m) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  norm_num
  ring

theorem Pro.SF.sf14_scoreFreePair {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {α : ℝ} (hα : 1 + s ≤ α) (hαx : α < ((d : ℝ) + 1) / 2)
    {β h₀ : ℝ} (hβ0 : 0 < β) (hβ : β < (d : ℝ) + 1 - 2 * α) (hh₀ : 0 < h₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, ∀ p ∈ Ioo (1 : ℝ) 2, ∃ Cp : ℝ,
      ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ r₀ → ∀ t : Icc (0 : ℝ) T,
        let r : ℝ := (1 / 2 : ℝ) ^ n
        let h : ℝ := h₀ * r ^ β
        let mr : ℝ := r ^ (((d : ℝ) + 1) / 2 - α) * Real.sqrt h
        let μ : Measure (Phase d) := densMeas (f t)
        let B := scoreFreeB K χ Zf r h t
        let A := scoreFreeA K χ Zf r h t
        let b := centerSecond (f t) B
        let a := centerSecond (f t) A
        -- the defining integrals are genuine (no junk values)
        (∀ z z', IntervalIntegrable (fun u => scoreFreeIntegrand K χ Zf r t u z z') volume
          (max ((t : ℝ) - h) 0) (t : ℝ)) ∧
        (∀ z, Integrable (fun z'' => f t z'' • B z z'') ∧
          Integrable (fun z'' => f t z'' • A z z'')) ∧
        AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) ∧
        AEStronglyMeasurable (Function.uncurry a) (μ.prod μ) ∧
        -- `‖b_r‖_2 + h‖a_r‖_2 ≤ C m_r`
        eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
            ENNReal.ofReal h * eLpNorm (Function.uncurry a) 2 (μ.prod μ) ≤
          ENNReal.ofReal (C * mr) ∧
        -- rows: the `L²(f_t)` norm in either variable, the other fixed, for `c = b_r, h a_r`
        (∀ z, AEStronglyMeasurable (b z) μ ∧ AEStronglyMeasurable (fun z' => b z' z) μ ∧
          AEStronglyMeasurable (fun z' => h • a z z') μ ∧
          AEStronglyMeasurable (fun z' => h • a z' z) μ) ∧
        (∀ z, eLpNorm (b z) 2 μ + eLpNorm (fun z' => b z' z) 2 μ ≤ ENNReal.ofReal (C * mr) ∧
          eLpNorm (fun z' => h • a z z') 2 μ + eLpNorm (fun z' => h • a z' z) 2 μ ≤
            ENNReal.ofReal (C * mr)) ∧
        -- `‖∇_{v,v'} b_r‖_p ≤ C_p r^{(d-1)/p-α} h^{1+1/p}`, with a genuine derivative a.e.
        (∀ᵐ q ∂(μ.prod μ), DifferentiableAt ℝ
          (fun vv : Pos d × Pos d => b (q.1.1, vv.1) (q.2.1, vv.2)) (q.1.2, q.2.2)) ∧
        AEStronglyMeasurable (Function.uncurry (velPairFDeriv b)) (μ.prod μ) ∧
        eLpNorm (Function.uncurry (velPairFDeriv b)) (ENNReal.ofReal p) (μ.prod μ) ≤
          ENNReal.ofReal (Cp * r ^ (((d : ℝ) - 1) / p - α) * h ^ (1 + 1 / p)) :=
  by
  have hχ' := to_sec2 hχ
  obtain ⟨L,Cw,Me,M1,Pd,hctl⟩ := exists_control hd hK2 hs hKb hr hw hf hsol hZ
  obtain ⟨r₀,hr₀,hsm⟩ := small_window L hh₀ hβ0
  obtain ⟨M,hM,hkern⟩ := kr_bounds hd hs hK2 hKb hχ'
  have hCK := kernelBounds_nonneg hd hKb
  have hD : 0 ≤ CK * 2^(1+s) := by positivity
  obtain ⟨C,hC,hrows⟩ := row_estimate (K := K) (χ := χ) (f := f) (Z := Zf) (L := L)
    hd hD hα Cw Me M1
  refine ⟨r₀,hr₀,8*C,fun p hp => ?_⟩
  obtain ⟨Cp,hCp,hder⟩ := derivative_estimate (K := K) (χ := χ) (f := f) (Z := Zf)
    (L := L) hd (by positivity : 0 ≤ 4*M) hα Cw Me M1 hp
  refine ⟨2*Cp,?_⟩
  intro n hn t r h mr μ B A b a
  have hr0 : 0 < r := by unfold r; positivity
  have hh : 0 < h := by unfold h; positivity
  have hmr : 0 ≤ mr := by unfold mr; positivity
  obtain ⟨hr2,hh1,hsmall⟩ := hsm r hr0 hn
  have hr1 : r ≤ 1 := by linarith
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
  have h1 : ∀ u ∈ Icc (start t h) (t:ℝ), |(fun _ => (1:ℝ)) u| ≤ 1 := by simp
  obtain ⟨LB,hLB⟩ := W.timed_lip hK2 hr0 htc htb hLr hlip
  have hBB := W.timed_bounded htb hub
  have hrowB := hrows W (hctl t) hpr hr0 hr1 _ hLB.continuous.measurable
    (W.timed_bound hr0 htb hub)
  have hb' := Pro.Fluct.centerRows hρ B hLB hBB hrowB
  obtain ⟨LA,hLA⟩ := W.timed_lip hK2 hr0 continuous_const h1 hLr hlip
  have hBA := W.timed_bounded h1 hub
  have hrowA := hrows W (hctl t) hpr hr0 hr1 _ hLA.continuous.measurable
    (W.timed_bound hr0 h1 hub)
  have he : timed K χ Zf r h t (fun _ => 1) = fun z z' => h • A z z' :=
    funext (fun z => funext (timed_A K χ r hh z))
  rw [he] at hLA hrowA hBA
  have ha' := Pro.Fluct.centerRows_scaled hρ A h hh hLA hBA hrowA
  obtain ⟨hib,hmb,hbm,hbr,hbn⟩ := hb'
  obtain ⟨hia,hma,ham,har,han⟩ := ha'
  obtain ⟨hdiff,hmeas,hnorm⟩ := Pro.Fluct.centerSecond_velocity hρ B hLB hBB hp.1
  have hraw := hder W (hctl t) hpr hr0 hr1 B hLB (fun z => by
    rw [mul_assoc 4 M]
    exact W.deriv_pt hK2 hr0 hLr hlip z)
  refine ⟨W.kernel_ii hK2 hr0,fun z => ⟨hib z,hia z⟩,hmb,hma,
    scale8 hC hmr hbn han, fun z => ⟨(hbm z).1,(hbm z).2,ham z⟩,
    fun z => ?_,hdiff,hmeas,?_⟩
  · have h4 : 4 * ENNReal.ofReal (C*mr) ≤ ENNReal.ofReal (8*C*mr) :=
      (le_add_of_nonneg_right (bot_le : 0 ≤ (0:ℝ≥0∞))).trans
        (scale8 hC hmr le_rfl bot_le)
    exact ⟨(hbr z).trans h4,(har z).trans h4⟩
  · refine hnorm.trans ((mul_le_mul_of_nonneg_left hraw (bot_le : 0 ≤ (2:ℝ≥0∞))).trans_eq ?_)
    rw [mul_assoc (2:ℝ) Cp,mul_assoc (2:ℝ),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num

#check Pro.SF.sf14_scoreFreePair
#print axioms Pro.SF.sf14_scoreFreePair
end KineticRiesz
