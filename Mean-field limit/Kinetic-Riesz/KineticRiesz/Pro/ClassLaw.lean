module

public import KineticRiesz.Pro.ClassLift
public import KineticRiesz.Pro.ThMainPaths
public import KineticRiesz.Impl.LaneA.ThClassProb
public import KineticRiesz.Frozen.LaneF.LikeCond

/-! Probability estimate for the full labelled trajectory event, with the
actual array distribution and arbitrary dependent noise. The representative
event is measured by outer measure. No measurable selection is assumed. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA

variable {d n N q : ℕ} {T s : ℝ} {side : Fin n → Fin q → ℕ} {hq : 2 * q ≤ d}
variable {Φ : ℝ → Phase d → Phase d} {μ : Phase d → ℝ}

theorem measurable_avgError (hs : 0 ≤ s) (hΦ : IsRieszCharSol s μ T Φ) :
    Measurable (avgError (N := N) s T Φ) := by
  have hpt (i : Fin N) : Measurable (fun Z : Config d N => ⨆ t : Icc (0 : ℝ) T,
      edist (particlePath (odeField s 1) T Z t i) (Φ t (Z i))) := by
    have h := (ThMain.trace_meas (d := d) hs T i).edist
      ((ThMain.char_meas hΦ.flow_continuous).comp (measurable_pi_apply i))
    simp_rw [ContinuousMap.edist_eq_iSup] at h
    exact h
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => hpt i)

theorem labelled_measurable (hq : 2 * q ≤ d) (e : Fin N ≃ Σ i, GridIdx (side i)) :
    Measurable (fun ξ : DataSp d q n side => fun a => arrayMap hq ξ (e a)) := by
  refine Measurable.of_eval fun i => ?_
  let U := LemEst.phRot q hq (gridAngle (e i).2)
  exact U.continuous.measurable.comp (show Measurable (fun ξ : DataSp d q n side =>
    ((ξ.1 (e i).1).1 + ξ.2.1 (e i).1 (e i).2, (ξ.1 (e i).1).2 + ξ.2.2 (e i).1 (e i).2)) from
    by fun_prop)

theorem arrayLaw_le (hq : 2 * q ≤ d) (P : Measure (DataSp d q n side))
    {B : Set (Config d N)} (hB : MeasurableSet B) (E : Set (DataSp d q n side))
    (h : ∀ e : Fin N ≃ Σ i, GridIdx (side i), ∀ ξ, (fun a => arrayMap hq ξ (e a)) ∈ B → ξ ∈ E) :
    arrayLaw hq N P B ≤ P E := by
  rw [arrayLaw, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
  refine (mul_le_mul_right (Finset.sum_le_sum (g := fun _ => P E) fun e _ => ?_) _).trans ?_
  · rw [Measure.map_apply (labelled_measurable hq e) hB]
    exact measure_mono fun ξ hξ => h e ξ hξ
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

theorem marginal_bad_bound {θ : ℝ} (P : Measure (DataSp d q n side))
    (hs : 0 ≤ s) (hΦ : IsRieszCharSol s μ T Φ)
    {ε : ℝ≥0∞} (E : Set (Fin n → Phase d))
    (h : ∀ ξ : DataSp d q n side, NoiseOK θ ξ.2.1 ξ.2.2 → ξ.1 ∉ E →
      ∀ e : Fin N ≃ Σ i, GridIdx (side i),
      avgError s T Φ (fun i => arrayMap hq ξ (e i)) < ε) :
    arrayLaw hq N P {Z | ε ≤ avgError s T Φ Z} ≤
      P {ξ | ¬ NoiseOK θ ξ.2.1 ξ.2.2} + (P.map Prod.fst) E := by
  refine (arrayLaw_le hq P (measurableSet_le measurable_const (measurable_avgError hs hΦ))
    ({ξ | ¬ NoiseOK θ ξ.2.1 ξ.2.2} ∪ Prod.fst ⁻¹' E) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl
      (Measure.le_map_apply measurable_fst.aemeasurable _)))
  intro e ξ hbad
  by_cases hnoise : NoiseOK θ ξ.2.1 ξ.2.2
  · exact Or.inr (by_contra fun hx => (not_le_of_gt (h ξ hnoise hx e)) hbad)
  · exact Or.inl hnoise

theorem exp_noise_zero {θ : ℝ} (hθ : 0 < θ) {nG : ℕ → ℕ}
    (hn : Tendsto (fun N => (nG N : ℝ)) atTop atTop) (L : ℝ) :
    Tendsto (fun N => ENNReal.ofReal ((1 + L) * Real.exp (-((nG N : ℝ) ^ θ) / 2)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun N => -((nG N : ℝ) ^ θ) / 2) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [((tendsto_rpow_atTop hθ).comp hn).eventually (eventually_ge_atTop (-2 * b))] with N hN
    change -2 * b ≤ (nG N : ℝ) ^ θ at hN
    linarith
  have hl := (Real.tendsto_exp_atBot.comp ht).const_mul (1 + L)
  simpa [Function.comp_def] using (ENNReal.tendsto_ofReal hl)


variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {β η lam A A' A'' R θ : ℝ} {P : (N : ℕ) → Measure (DataSp d q (nG N) (sd N))}

theorem sublaw_outer {δ : ℝ} (hprob : ∀ N, IsProbabilityMeasure (P N))
    (hlike : LikeCond μ δ nG sd P) (E : (N : ℕ) → Set (Fin (nG N) → Phase d))
    (he : Tendsto (fun N => ((nG N : ℝ≥0∞) ^ δ) *
      (Measure.pi (fun _ : Fin (nG N) => densMeas μ)) (E N)) atTop (𝓝 0)) :
    Tendsto (fun N => (P N).map Prod.fst (E N)) atTop (𝓝 0) := by
  let ν (N : ℕ) := Measure.pi (fun _ : Fin (nG N) => densMeas μ)
  let : ∀ N, IsProbabilityMeasure (P N) := hprob
  let : ∀ N, IsProbabilityMeasure ((P N).map Prod.fst) :=
    fun N => ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨R', hR', hw, hmass⟩ := hlike
  have h := ThClass.tendsto_measure_of_sublaw (fun N => (P N).map Prod.fst) R' ν
    (fun N => (nG N : ℝ≥0∞) ^ δ) hR' hw hmass (fun N => toMeasurable (ν N) (E N))
    (fun N => measurableSet_toMeasurable _ _) (by simpa only [measure_toMeasurable] using he)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun N => measure_mono (subset_toMeasurable _ _))

/-- Finite-N reduction to the good representatives, including the likelihood
factor. The argument does not use a density bound on the full particle law. -/
theorem tracking_probability_of_reps (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4) (hq0 : 0 < q)
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hT0 : 0 < T) (hT : ENNReal.ofReal T < rieszTMax s μ)
    {c : ℝ} {h : Phase d → ℝ} (hbump : BumpWith q hq c h μ)
    (hΦ : IsRieszCharSol s μ T Φ)
    (ha : AdmData hq θ nG sd P) {κ Csp : ℝ} (hlike : LikeCond μ κ nG sd P)
    (hreps : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => ((nG N : ℝ≥0∞) ^ κ) *
      (Measure.pi (fun _ : Fin (nG N) => densMeas μ))
        {x | ¬ repGood s hq lam A A' A'' R K δ T Csp Φ N (m N) (sd N) ε x}) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => arrayLaw hq N (P N)
      {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i, ⨆ t : Icc (0 : ℝ) T,
        edist (particlePath (odeField s 1) T Z t i) (Φ t (Z i))}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨ε', hε', hεs⟩ := exists_between hε
  let E (N : ℕ) := {x | ¬ repGood s hq lam A A' A'' R K δ T Csp Φ N (m N) (sd N) ε' x}
  obtain ⟨L, hL, hlip⟩ := reference_lipschitz hd hs0 hsd hbump hT0 hT hΦ
  have hb := tc19_eventual_bound hd hs0 hsd hp horb hq0 hP hG hK hδ hT0 Csp hL hlip
    (reference_equivariant hd hs0 hsd hbump hΦ)
  have hn := ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
  have hθ : 0 < θ := lt_trans hP.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.1
  have ht := (exp_noise_zero hθ hn L).const_add ε'
  rw [add_zero] at ht
  have hlim := ha.2.2.1.add (sublaw_outer ha.1 hlike E (hreps ε' hε'))
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hb, ht.eventually_lt_const hεs] with N hbN htN
  exact marginal_bad_bound (P N) hs0 hΦ (E N)
    (fun ξ hξ hgood e => (hbN ε' ξ hξ (not_not.mp hgood) e).trans_lt htN)

end KineticRiesz.Pro.Class
