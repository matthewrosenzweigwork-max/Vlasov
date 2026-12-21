module
public import KineticRiesz.Ext.KRTagMoment.Lag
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

theorem visit_weighted (hd : 2 ≤ d) (ha : 1 ≤ α) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hC : C ≠ ⊤) (Cw Me M1 : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {Pd r h : ℝ} {t : Icc (0:ℝ) T},
    Window K χ f Z L t h → Control K f Z L Cw Me M1 Pd t →
    0 < r → r ≤ 1 → ∀ z : Phase d, ∀ k : Pos d → ℝ≥0∞,
    PairDecay k z.1 C α → (∀ x, k x ≠ ⊤) →
    ∫⁻ w, k w.1 * occ Z t h r (w,z) ∂densMeas (f t)
       ≤ B * ENNReal.ofReal (r^(lagPower d α δ+δ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨U,hU,hU'⟩ := hit_mass hd1 (p:=0) le_rfl (by linarith) Me M1
  refine ⟨ENNReal.ofReal Cw * (diagConst C U * ENNReal.ofReal (1/δ)),
    by unfold diagConst; finiteness,?_⟩
  intro Pd r h t W ctl hr hr1 z k hK hfin
  obtain ⟨wt,m,hwt,hg,hmeas,hmi,hmM,hm1,henv,hdom⟩ := ctl.env
  have hdr := fun (u : ℝ) (hu : u ∈ Icc (start t h) (t:ℝ)) =>
    ctl.drift u ⟨(le_max_right _ _).trans hu.1,hu.2⟩
  have hp : 0 ≤ Pd := (norm_nonneg _).trans (ctl.drift _ (right_mem_Icc.mpr t.2.1) 0)
  have hPc := pairPath_continuousOn (fun u hu => W.force u (Ioc_subset_Icc_self hu))
    (zero_lip W.cut K) (le_refl 2) W.path
  have ht := lag_weighted z hK
    (fun u hu hu' => hU' W.path W.force (zero_lip W.cut K) (le_refl 2)
      (width t h) W.small hwt hmeas hmi hmM hm1 hp henv (hdr u hu) hu hu' hr z)
    ha hδ hr hr1 (start_le t W.pos) ((width t h).trans W.le) hwt hPc
  rw [mul_assoc (ENNReal.ofReal Cw)]
  refine le_trans ?_ (mul_le_mul_right ht _)
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _ hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun w => ?_)
  change ENNReal.ofReal (f t w) * (k w.1 * occ Z t h r (w,z)) ≤ _
  rw [occ,← lintegral_const_mul' _ _ (hfin _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  have hx : ind Z t r u (w,z) ≤ (closedBall (0:Pos d) (3*r)).indicator 1 (relX (P Z t) z u w) := by
    unfold ind
    by_cases hw : rel Z t (w,z) u ∈ closedBall (0:Pos d) (2*r)
    · have hw3 : relX (P Z t) z u w ∈ closedBall (0:Pos d) (3*r) :=
        closedBall_subset_closedBall (by linarith) hw
      rw [indicator_of_mem hw,indicator_of_mem hw3]; exact le_rfl
    · rw [indicator_of_notMem hw]; exact bot_le
  have hw := hdom w
  rw [ENNReal.ofReal_mul ctl.cw] at hw
  simp only [hitWt,neg_zero,ENNReal.rpow_zero,mul_one]
  exact (mul_le_mul' hw (mul_le_mul' (le_refl (k w.1)) hx)).trans_eq (by ac_rfl)

#print axioms visit_weighted
end KineticRiesz.Pro.Tagged
