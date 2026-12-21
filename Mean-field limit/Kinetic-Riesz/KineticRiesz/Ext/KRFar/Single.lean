module
public import KineticRiesz.Ext.KRFar.Event
public import KineticRiesz.Ext.KRFar.Transfer
public import KineticRiesz.Ext.KRFar.Diagonal
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged.FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}


theorem single (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (ha : Measurable A) (hb : ∀ x, ‖A x‖ ≤ C) (hψ : IsPhaseCutoff ψ)
    (i : ℕ) (tν : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ N in atTop, ∀ hi : i < N, prodLaw f₀ N {Z | ε ≤ dist
      (JCutN K A ψ R f T tν Z ⟨i,hi⟩) (JN K A f T tν Z ⟨i,hi⟩)} ≤ δ := by
  refine diagonal fun r hr' => ?_
  haveI := fun N => prodLaw_isProbabilityMeasure' hf.1 N
  have hm N := G_meas ha hψ hsol (r N) i N
  have hn : ∀ N p, 0 ≤ G A ψ (r N) f T i N p := by
    intro N p
    unfold G
    split <;> positivity
  have hq := integral_transfer (Q := prodLaw f₀) hd hK2 hs hKb hr hw hf hT0 hT (fun _ _ h => h)
    hsol (fun N => G A ψ (r N) f T i N) hm hn (G_limit ha hb hψ hf hsol i hr')
    (ENNReal.ofReal (ε / 2 / max 1 (T:ℝ))) (by positivity)
  filter_upwards [hq.eventually (gt_mem_nhds hδ),eventually_ge_atTop 2] with N hqN hN
  intro hi
  refine (measure_mono ?_).trans hqN.le
  intro Z hz
  refine (event (R := r N) ha hb hψ hf hsol hN ⟨i,hi⟩ Z tν hε hz).trans ?_
  apply le_of_eq
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have ht' : clampT T t = ⟨t,ht⟩ := projIcc_of_mem _ ht
  simp only [dite_eq_left ht,G,dite_eq_left hi,ofReal_norm,ht']

#print axioms single
end KineticRiesz.Pro.Tagged.FarField
