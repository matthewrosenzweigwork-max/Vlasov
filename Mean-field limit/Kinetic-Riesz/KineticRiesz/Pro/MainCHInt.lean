module
public import KineticRiesz.Pro.MainCHBound
public import KineticRiesz.Pro.MainCMoment

/-! Absolute integrability of H at each fixed scale, using the
uniform first moment for the centered singular kernel. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneB.Vacuum
variable {χ : Pos d → ℝ} {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}



theorem H_integrable {L : ℝ} {t : ℝ} (hL : 0 ≤ L)
    (hl : ∀ p q, |U (t,p)-U (t,q)| ≤ L * ‖p-q‖)
    (hK : Measurable K) (hf : Measurable (vlasovForce K (f t)))
    {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {C : ℝ}
    (hM : ∀ x : Pos d, ∫⁻ y, ‖K (x - y.1) - vlasovForce K (f t) x‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun p : Phase d × Phase d × Phase d => H K f U t p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ)) := by
  have hm := H_meas hK hf U
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  have hpt (x y z : Phase d) :
      ‖H K f U t x y z‖ₑ ≤ ENNReal.ofReal (2*L) * ‖K (x.1-z.1) - vlasovForce K (f t) x.1‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).trans_le (H_bound hL hl K f x y z))
  refine lt_of_le_of_lt (b := ∫⁻ _ : Phase d, ENNReal.ofReal (2*L) * ENNReal.ofReal C ∂μ) ?_
    (by rw [lintegral_const, measure_univ, mul_one]; finiteness)
  refine lintegral_mono fun x => ?_
  have hm' : Measurable (fun p : Phase d × Phase d => H K f U t x p.1 p.2) := hm.comp (measurable_const (a := x) |>.prodMk measurable_id)
  rw [lintegral_prod _ hm'.enorm.aemeasurable]
  refine le_trans ?_ (show (∫⁻ _ : Phase d, ENNReal.ofReal (2*L) * ENNReal.ofReal C ∂μ) ≤ _
    from by rw [lintegral_const, measure_univ, mul_one])
  refine lintegral_mono fun y => (lintegral_mono (hpt x y)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hM x.1) _

theorem H_actual_integrable (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b)
    (hN : 2 ≤ N) (hR : 0 < R) (hR1 : R ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hr1 : r ≤ 1/2) (hb1 : b ≤ 1) (hlam : 0 < lam) (cut : Bool)
    (hQ : ∀ v ∈ Icc (0:ℝ) T, IsPairPath K χ f N R (max (v-h) 0) v (Q v)) :
    let U := B K χ ψ f (aAt a₀ Z) r b lam h cut Q
    let P := project (fun t => densMeas (f t)) U
    ∀ t ∈ Icc (0:ℝ) T, Integrable (fun p : Phase d × Phase d × Phase d => H K f P t p.1 p.2.1 p.2.2)
      ((densMeas (f t)).prod ((densMeas (f t)).prod (densMeas (f t)))) := by
  intro U P t ht
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  obtain ⟨L, _, hL, _⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (s_lt_of_eqRange hr) hw hsol
  obtain ⟨CR, _, hKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  have hG := pairG_continuous_joint hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb lam cut
  obtain ⟨M,LG,hGL⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hr₀ hb
    hr1 hb1 hlam cut
  have hbound : ∀ p, |U (t,p)| ≤ (M:ℝ)*h := fun p =>
    (pairBA_bound hh ht (fun u hu => (hGL u hu).1) Q p).1
  have hlip := pairB_phase_lip hN hh ht hL (hKR R hR hR1) hG hQ hGL
  have hpos := pairLip_nonneg L (CR * R ^ (-(2+s))).toNNReal LG hh
  have hpl := project_lip_at (ν := fun t => densMeas (f t)) (by positivity) hpos hbound hlip
  obtain ⟨C,_,hM⟩ := centered_kernel_moment hd hK2 hs hKb hr hw hsol hZ
    (p := 1) le_rfl (by rw [mul_one]; linarith [s_lt_of_eqRange hr])
  refine H_integrable (by positivity) hpl
    (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn) (hL t ht).continuous.measurable
    (C := C) ?_
  intro x
  simpa only [ENNReal.rpow_one,densAt,densMeas] using hM t ht x

#print axioms H_actual_integrable
end KineticRiesz.Pro.MainC
