module
public import KineticRiesz.Ext.KRTagMoment.First
public import KineticRiesz.Ext.KRTagMoment.DiagBound
public import KineticRiesz.Ext.KRTagMoment.Distinct
public import KineticRiesz.Ext.KRTagMoment.Scale
public import KineticRiesz.Ext.SMean.Estimate
public import KineticRiesz.Ext.SMean.TagPair
/-! Actual material derivative error under product laws, lines 3540–3608.
Choose the window prefactor equal to one and shrink r₀ if necessary. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneE.Criterion

theorem ofReal_rate (L : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    ENNReal.ofReal (L*x) ≤ ENNReal.ofReal L * ENNReal.ofReal y := by
  rw [mul_comm L x,ENNReal.ofReal_mul hx,mul_comm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hy) _

theorem rate_prod (L : ℝ) (B : ℝ≥0∞) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x*(y*z) ≤ w) :
    B * ENNReal.ofReal x * ENNReal.ofReal (L*y*z) ≤ B * ENNReal.ofReal L * ENNReal.ofReal w := by
  rw [mul_assoc L y z,mul_comm L (y*z),ENNReal.ofReal_mul (mul_nonneg hy hz)]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal h) _)
  rw [ENNReal.ofReal_mul hx]
  exact le_of_eq (by ac_rfl)
theorem tag_error {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {α β ε p γ : ℝ} (hp : TaggedPowers d s α β ε p γ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n : ℕ, (1/2:ℝ)^n ≤ r₀ → ∀ t : Icc (0:ℝ) T, ∀ N : ℕ, 2 ≤ N →
        (N:ℝ)^(-((1+ε)/(2*(d-α)))) ≤ (1/2:ℝ)^n → ∀ i : Fin N,
        let r := (1/2:ℝ)^n
        let b := centerSecond (f t) (scoreFreeB K χ Zf r (r^β) t)
        eLpNorm (tagDerivative K (f t) b i) 1 (prodLaw (f t) N) ≤
          C * ENNReal.ofReal (r^(((d:ℝ)+1)/2-α-β/2) + (N:ℝ)^(-γ)) := by
  have hp1 : 1 < p := by linarith [hp.hp]
  have hpd : (1+s)*p < d := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hp.hs (by linarith)) hp.hpd
  obtain ⟨C,hC,hdis⟩ := distinct_control hd hK2 hs hKb hr hw hf hsol hZ hp1.le hp.hp'.le hpd
  obtain ⟨r₁,hr₁,_,hp'⟩ := sf14_scoreFreePair hd hK2 hs hKb hr hw hf hT hsol hZ hχ
    hp.hs hp.hα hp.hβ hp.hβ' (one_pos)
  obtain ⟨Cp,hder⟩ := hp' p ⟨hp1,hp.hp'⟩
  obtain ⟨r₂,hr₂,D,hD,hdiag⟩ := diag_bound hd hK2 hs hKb hr hw hf hsol hZ hχ
    hp.hs hp.hα hp.hβ (one_pos)
  obtain ⟨r₃,hr₃,M,hmean⟩ := projected_mean hd hK2 hs hKb hr hw hf hT hsol hZ hχ
    hp.hs hp.hα hp.hβ hp.hβ' (one_pos)
  simp only [one_mul] at hder hdiag hmean
  refine ⟨min r₁ (min r₂ r₃),lt_min hr₁ (lt_min hr₂ hr₃),
    2*D + 2*ENNReal.ofReal M + C*ENNReal.ofReal Cp, by finiteness,?_⟩
  intro n hn t N hN hrN i r b
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρ := isProbDensity_of_continuous (hsol.regular _ t.2).1.continuous
    (hsol.nonneg _ t.2) (isProbabilityMeasure_densMeas_sol hf hsol t.2)
  have : IsProbabilityMeasure (densMeas (f t)) := Pro.Fluct.CenterVel.prob hρ
  have : IsProbabilityMeasure (prodLaw (f t) N) := by
    unfold prodLaw
    infer_instance
  obtain ⟨hn₁,h23⟩ := le_min_iff.mp hn
  obtain ⟨hn₂,hn₃⟩ := le_min_iff.mp h23
  obtain ⟨_,_,_,_,_,_,_,_,hdm,hdn⟩ := hder n hn₁ t
  obtain ⟨hi,hz,hR⟩ := hdis t t.2 b hdm (hdn.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hm,hL⟩ := hdiag r ⟨hr0,hn₂⟩ t
  obtain ⟨hrep,hdi,hmr,_⟩ := hp.rates hd hN hrN hr1
  let a := ((d:ℝ)+1)/2-α-β/2
  let E := r^a + (N:ℝ)^(-γ)
  have hEN : (N:ℝ)^(-γ) ≤ E := le_add_of_nonneg_left (by positivity)
  have hEr : r^a ≤ E := le_add_of_nonneg_right (by positivity)
  rw [restore K _ _ hN,add_mul,add_mul]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans
    (add_le_add ?_ ?_)) ?_)
  · refine (diag_L1 hρ hN i hm).trans ((mul_le_mul_right hL _).trans ?_)
    refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hrep.trans hEN)) _)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by unfold r; ac_rfl)
  · refine (mean_L1 hρ hN i hi hz).trans ((mul_le_mul_right (hmean n hn₃ t) _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_right (ofReal_rate M (by positivity) (hmr.trans hEr)) _
  · have h1 := ENNReal.one_le_ofReal.2 hp1.le
    refine (eLpNorm_le_eLpNorm_of_exponent_le h1).trans ((hR N hN i).trans
      ((mul_le_mul_right hdn _).trans ?_))
    exact rate_prod Cp C (by positivity) (by positivity) (by positivity) (hdi.trans hEN)

#print axioms tag_error
end KineticRiesz.Pro.Tagged
