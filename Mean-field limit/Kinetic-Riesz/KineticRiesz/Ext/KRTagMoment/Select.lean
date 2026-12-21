module
public import KineticRiesz.Ext.KRTagMoment.Retained
public import KineticRiesz.Ext.SMean.Sum
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

theorem select_shells {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {α β ε p γ : ℝ} (hp : TaggedPowers d s α β ε p γ)
    (k : ℕ) (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    ∃ m : ℕ → ℕ, (∀ n, a n ≤ m n) ∧
      Tendsto (fun n => Real.sqrt (k+n:ℕ) * ((1/2:ℝ)^(m n))^((d:ℝ)-α)) atTop (𝓝 0) ∧
      ∃ r : ℕ → ℝ≥0∞, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ (t : Icc (0:ℝ) T) (i : Fin (k+n)),
        eLpNorm (cost K χ f Zf β (a n) (m n) i t) 1 (prodLaw (f t) (k+n)) ≤ r n := by
  obtain ⟨hρ,hu,huρ,hδ⟩ := hp.positive hd
  obtain ⟨r₀,hr₀,C,hC,hret⟩ := retained_cost hd hK2 hs hKb hr hw hf hT hsol hZ hχ hp
  have hsft : Tendsto (fun n : ℕ => k+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  have hsb : Tendsto (fun n : ℕ => n-k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+k)] with n hn using by omega
  obtain ⟨m,hm,hsc,hcut,hsum⟩ := dyadic_summability hδ hp.hγ hu hρ huρ
    (fun n => a (n-k)) (ha.comp hsb)
  have hr0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hsum) (Or.inr hC)
  simp only [ENNReal.ofReal_zero,mul_zero] at hr0
  refine ⟨fun n => m (k+n),fun n => by simpa using hm (k+n),hcut.comp hsft,
    _,hr0.comp hsft,?_⟩
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp ha
  filter_upwards [hsft.eventually (eventually_ge_atTop 2),
    hl.eventually (gt_mem_nhds hr₀)] with n hn hsmall t i
  simp only [Function.comp_apply,Nat.add_sub_cancel_left]
  exact hret _ _ hsmall.le t _ hn (by simpa using hsc (k+n) hn) i

#print axioms select_shells
end KineticRiesz.Pro.Tagged
