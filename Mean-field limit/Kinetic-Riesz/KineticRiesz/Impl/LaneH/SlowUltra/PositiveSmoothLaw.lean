module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactRadius
public import KineticRiesz.Impl.LaneF.RestoreBasic
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactRefEntropy
public import KineticRiesz.Impl.LaneH.SlowUltra.SmoothNoMarginal
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedBudget

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal ContDiff
variable {d N : ℕ}

theorem margLE_klDiv_le_prod {f : Phase d → ℝ} (hf : IsProbDensity f)
    (P : Measure (Config d N)) [IsFiniteMeasure P] (k : ℕ) (hk : k ≤ N) :
    klDiv (margLE k hk P) (prodLaw f k) ≤ klDiv P (prodLaw f N) := by
  have := LaneE.prodLaw_isProbabilityMeasure hf N
  have := LaneE.densMeas_isProbabilityMeasure hf
  have hm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have h := klDiv_map_le P (prodLaw f N) hm
  change klDiv (margLE k hk P) (margLE k hk (prodLaw f N)) ≤ _ at h
  have he : margLE k hk (prodLaw f N) = prodLaw f k :=
    KineticRiesz.Impl.LaneF.restore_margLE_pi (densMeas f) hk
  rwa [he] at h

theorem margLE_everyLabel {K : Set (Phase d)} (hK : MeasurableSet K)
    {P : Measure (Config d N)} (h : ∀ᵐ Z ∂P, Z ∈ everyLabel N K) (k : ℕ) (hk : k ≤ N) :
    ∀ᵐ Z ∂margLE k hk P, Z ∈ everyLabel k K := by
  have hm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  rw [margLE,ae_map_iff hm.aemeasurable]
  · exact h.mono fun _ hZ i => hZ (Fin.castLE hk i)
  · exact measurable_everyLabel hK k

theorem integral_withDensity_ofReal_nonneg {X : Type*} [MeasurableSpace X]
    (P : Measure X) {g u : X → ℝ} (hm : Measurable g) (hg : ∀ x, 0 ≤ g x) :
    (∫ x, u x ∂(P.withDensity (fun z => ENNReal.ofReal (g z)))) = ∫ x, g x*u x ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg _),smul_eq_mul]

/-- Approximate one actual symmetric finite-particle law by a smooth compact
density. All block divergences are controlled against the original positive
reference, not a moving compact substitute. -/
theorem positive_reference_smooth_law (hd : 2 ≤ d) {f : Phase d → ℝ}
    (hf : IsProbDensity f) (hfc : ContDiff ℝ ∞ f) (hfp : ∀ z, 0 < f z)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (hPs : IsSymmetric P)
    {C : ℝ} (hC : 0 < C) (hPcap : P ≤ ENNReal.ofReal C • volume)
    (hKL : klDiv P (prodLaw f N) ≠ ⊤)
    {L : ℕ} (φ : Fin L → Config d N → ℝ) (hφ0 : ∀ l Z, 0 ≤ φ l Z) (hφm : ∀ l, Measurable (φ l))
    (hφi : ∀ l, Integrable (φ l) P)
    (hφq : ∀ q : Phase d → ℝ, IsCcProbDensity q → ∀ l, Integrable (φ l) (prodLaw q N))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Config d N → ℝ, IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∃ u : Phase d → ℝ, IsCcProbDensity u ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ densLaw q ≤ c • prodLaw u N) ∧
      (∀ l, (∫ Z, φ l Z ∂densLaw q) ≤ (∫ Z, φ l Z ∂P) + 2*δ) ∧
      (∀ k, ∀ hk : k ≤ N, klDiv (margLE k hk (densLaw q)) (prodLaw f k) ≤
        klDiv (margLE k hk P) (prodLaw f k) + ENNReal.ofReal (2*δ)) ∧
      klDiv (densLaw q) (prodLaw f N) ≤ klDiv P (prodLaw f N) + ENNReal.ofReal (2*δ) := by
  let hfm := hfc.continuous.measurable
  have hfPr (j : ℕ) := LaneE.prodLaw_isProbabilityMeasure hf j
  have hLim := radiusConditional_toReal_tendsto P
  have hev1 : ∀ᶠ n in atTop, 0 < (P (radiusEvent d N n)).toReal :=
    hLim.eventually (eventually_gt_nhds zero_lt_one)
  have hevI : ∀ᶠ n in atTop, ∀ l : Fin L, (∫ Z, φ l Z ∂radiusConditional P n) ≤
      (∫ Z, φ l Z ∂P) + δ := by
    simpa only [Finset.mem_univ,true_implies] using
      (Finset.univ : Finset (Fin L)).eventually_all.2 (fun l _ => by
        have hh := (Metric.tendsto_nhds.1 (radiusConditional_integral_tendsto P (hφm l) (hφi l))) δ hδ
        filter_upwards [hh] with n hn
        rw [Real.dist_eq] at hn
        have := (abs_lt.mp hn).2
        linarith)
  have hevF : ∀ᶠ n in atTop, klDiv (radiusConditional P n) (prodLaw f N) ≤
      klDiv P (prodLaw f N) + ENNReal.ofReal δ := by
    have hh := radiusConditional_entropy_upper (Q := prodLaw f N) P measurable_id
      (by simpa only [Measure.map_id] using hKL) δ hδ
    simpa only [Measure.map_id] using hh
  have hevK : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (N+1), ∀ hk : k ≤ N,
      klDiv (margLE k hk (radiusConditional P n)) (prodLaw f k) ≤
        klDiv (margLE k hk P) (prodLaw f k) + ENNReal.ofReal δ := by
    refine (Finset.range (N+1)).eventually_all.2 (fun k hk' => ?_)
    have hk : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk')
    have hm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    have hfin : klDiv (margLE k hk P) (prodLaw f k) ≠ ⊤ :=
      ((margLE_klDiv_le_prod hf P k hk).trans_lt hKL.lt_top).ne
    have hh := radiusConditional_entropy_upper P hm hfin δ hδ
    exact hh.mono (fun _ h _ => h)
  rcases (hev1.and (hevI.and (hevF.and hevK))).exists with ⟨n,hn,hI,hF,hK⟩
  let B := Metric.closedBall (0 : Phase d) (n:ℝ)
  let p := P (radiusEvent d N n)
  have hp0 : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hn).1.ne'
  let R := radiusConditional P n
  have hR : IsProbabilityMeasure R := inferInstance
  have hPK : ∀ᵐ Z ∂R, Z ∈ everyLabel N B := (radiusConditional_good P hPs hp0).2
  have hRs : IsSymmetric R := (radiusConditional_good P hPs hp0).1
  have hD0 : R ≤ (p⁻¹ * ENNReal.ofReal C) • volume := by
    have h' : P.restrict (radiusEvent d N n) ≤ ENNReal.ofReal C • volume :=
      Measure.restrict_le_self.trans hPcap
    dsimp only [R]
    rw [radiusConditional,ite_eq_right hp0,ProbabilityTheory.cond,← smul_smul]
    intro A
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (h' A) _
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨A⟩ := cutReference_exists hd hf hfp hfc hB
  have hA := isProbDensity_of_isCcProbDensity A.hq
  have hAProb (j : ℕ) := LaneE.prodLaw_isProbabilityMeasure hA j
  have hBn : B.Nonempty := ⟨0,Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)⟩
  obtain ⟨z,hz,hmin⟩ := hB.exists_isMinOn hBn hfc.continuous.continuousOn
  let m := f z / A.a
  have hm : 0 < m := div_pos (hfp _) A.ha
  have hqB : ∀ z ∈ B, m ≤ A.q z := by
    intro y hy
    rw [A.hqE y,A.hχK y hy,mul_one]
    exact div_le_div_of_nonneg_right (hmin hy) A.ha.le
  have hD := prodLaw_ref_pos_dom_of_volume_dom hA A.hq.1.continuous.measurable hm
    Metric.isClosed_closedBall.measurableSet hqB hD0 hPK
  let c := (p⁻¹ * ENNReal.ofReal C) * (ENNReal.ofReal (m^N))⁻¹
  have hc0 : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top P _)) (ne_of_gt (ENNReal.ofReal_pos.2 hC)))
    (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hp0) ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos hm _))))
  have hRfin : klDiv R (prodLaw A.q N) ≠ ⊤ := by
    have hr := klDiv_le_of_le_smul_pos (ENNReal.toReal_pos hc0 hc)
      (by simpa only [ENNReal.ofReal_toReal hc] using hD)
    exact (hr.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨g,hgm,hg,hgR⟩ := withDensity_bounded_shape (prodLaw A.q N) R hc hc0 hD
  have hgProb : IsProbabilityMeasure ((prodLaw A.q N).withDensity (fun Z => ENNReal.ofReal (g Z))) := hgR ▸ hR
  have hgSym : IsSymmetric ((prodLaw A.q N).withDensity (fun Z => ENNReal.ofReal (g Z))) := hgR ▸ hRs
  obtain ⟨q,h,hq,hqS,hqh,hhm,hh,_hL,hObs,hKδ,hFull,_hFull'⟩ :=
    exists_smoothed_law_ac A.hq hgm hg hgProb hgSym φ hφ0 hφm (hφq A.q A.hq) hδ
  have hqi : Integrable q := by
    by_contra hi
    have he := integral_undef hi
    rw [hq.2.2.2] at he
    norm_num at he
  have hqPr : IsProbabilityMeasure (densLaw q) := by
    constructor
    rw [densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hq.2.2.1),hq.2.2.2,ENNReal.ofReal_one]
  have hδadd : ENNReal.ofReal δ + ENNReal.ofReal δ = ENNReal.ofReal (2*δ) := by
    rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
  refine ⟨q,hq,hqS,⟨A.q,A.hq,c,hc,?_⟩,?_,?_,?_⟩
  · rw [hqh,← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun Z => (ENNReal.ofReal_le_ofReal (hh Z).2).trans_eq
      (ENNReal.ofReal_toReal hc))
  · intro l
    calc
      _ = ∫ Z, h Z * φ l Z ∂prodLaw A.q N := by
        rw [hqh,integral_withDensity_ofReal_nonneg _ hhm (fun Z => (hh Z).1)]
      _ ≤ (∫ Z, g Z * φ l Z ∂prodLaw A.q N) + δ := (hObs l).1
      _ = (∫ Z, φ l Z ∂R) + δ := by
        rw [hgR,integral_withDensity_ofReal_nonneg _ hgm (fun Z => (hg Z).1)]
      _ ≤ _ := by linarith [hI l]
  · intro k hk
    have hmK : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    have hRPr : IsProbabilityMeasure (margLE k hk R) :=
      (Measure.isProbabilityMeasure_map_iff hmK.aemeasurable).2 inferInstance
    have hQR : IsProbabilityMeasure (margLE k hk (densLaw q)) :=
      (Measure.isProbabilityMeasure_map_iff hmK.aemeasurable).2 inferInstance
    have hfin := ((margLE_klDiv_le_prod hA R k hk).trans_lt hRfin.lt_top).ne
    have href := margLE_everyLabel Metric.isClosed_closedBall.measurableSet hPK k hk
    have hK' : klDiv (margLE k hk (densLaw q)) (prodLaw A.q k) ≤
        klDiv (margLE k hk R) (prodLaw A.q k) + ENNReal.ofReal δ := by
      rw [hgR]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      simpa only [margLE_add_eq_marg] using (hKδ k j rfl).1
    have hqK := A.klDiv_compare hf hfm _ _ href hfin hK'
    refine hqK.trans ((add_le_add_left (hK k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk) _).trans ?_)
    rw [add_assoc,hδadd]
  · rw [← hgR] at hFull
    have hqF := A.klDiv_compare hf hfm _ _ hPK hRfin hFull
    refine hqF.trans ((add_le_add_left hF _).trans ?_)
    rw [add_assoc,hδadd]

end KineticRiesz.Impl.LaneH.SlowUltra
