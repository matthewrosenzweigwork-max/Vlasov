module
public import KineticRiesz.Ext.KRTight.Sample
public import KineticRiesz.Ext.KRImpulse.Concrete
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d m N : ℕ} {q : ℝ} {T : ℝ≥0}
  {ψ : Phase d → ℝ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {Kl : ℕ → Pos d → Pos d} {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)}
  {f : ℝ → Phase d → ℝ}

theorem prob_pi_of_prob {k : ℕ} {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    (Q : (n : ℕ) → Measure (A n)) {E : Type} [MetricSpace E]
    (F G : (n : ℕ) → A n → Fin k → E)
    (h : ∀ i, ∀ ε > (0:ℝ), Tendsto
      (fun n => Q n {x | ε ≤ dist (F n x i) (G n x i)}) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), Tendsto (fun n => Q n {x | ε ≤ dist (F n x) (G n x)}) atTop (𝓝 0) := by
  intro ε hε
  let S := fun n (i : Fin k) => {x | ε/2 ≤ dist (F n x i) (G n x i)}
  have ht : Tendsto (fun n => ∑ i, Q n (S n i)) atTop (𝓝 0) := by
    simpa [S] using tendsto_finsetSum Finset.univ (fun i _ => h i _ (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono (t := ⋃ i, S n i) ?_).trans (measure_iUnion_fintype_le _ _)
  intro x hx
  by_contra hnot
  exact (not_lt.mpr hx) (lt_of_le_of_lt
    ((dist_pi_le_iff (half_pos hε).le).mpr (fun i =>
      (lt_of_not_ge (fun h' => hnot (mem_iUnion.mpr ⟨i,h'⟩))).le))
    (half_lt_self hε))
theorem far_vec (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {k : ℕ} (tν : Fin m → ℝ)
    {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T,Hq d q)}
    (hζ : ∀ n Z t ξ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d,ℂ)) ξ =
      empFluct K f T (k+n) Z t ξ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Config d k × C(Icc (0:ℝ) T,Hq d q)}
    (hjoint : letI := fun n => LaneE.prodLaw_isProbabilityMeasure hf.1 (k+n)
      TendstoInDistribution (fun n Z => ((fun j => Z (Fin.castAdd n j)),ζN n Z))
        atTop W (fun n => prodLaw f₀ (k+n)) P)
    (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) 
    (hfar : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop, prodLaw f₀ (k+n) {x | ε ≤
        dist (fun i : Fin k => JCutN K (Kl j) ψ R f T tν x (Fin.castAdd n i))
          (fun i => JN K (Kl j) f T tν x (Fin.castAdd n i))} ≤ δ) :
    let hc := LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
    Far (fun n => prodLaw f₀ (k+n)) (obs k ζN)
      (fun j => impulses k K (Kl j) f T tν) (cutVec k hc tν hψ hl hφ) := by
  intro hc j ε hε δ hδ
  have hδ2 : 0 < δ/2 := ENNReal.div_pos hδ.ne' (by norm_num)
  filter_upwards [hfar j _ (half_pos hε) _ hδ2, eventually_ge_atTop 1] with R hR hR1
  have hrp := zero_lt_one.trans_le hR1
  let S (n : ℕ) (x : Config d (k+n)) (i : Fin k) :=
    JCutN K (Kl j) ψ R f T tν x (Fin.castAdd n i)
  let G (n : ℕ) (x : Config d (k+n)) (i : Fin k) :=
    taggedImpulse hc hψ hl hφ j hrp tν (x (Fin.castAdd n i), ζN n x)
  have hsamp := prob_pi_of_prob (fun n => prodLaw f₀ (k+n)) G S (fun i =>
    sample_replacement hd hK2 hs hKb hr hw hf hT0 hT hsol hZ i tν hζ hjoint hψ hl hφ j hrp)
  unfold Near
  filter_upwards [hR,(hsamp _ (half_pos hε)).eventually (gt_mem_nhds hδ2)] with n hn hn'
  have hG (x : Config d (k+n)) : cutVec k hc tν hψ hl hφ j R (obs k ζN n x) = G n x := by
    funext i
    simp only [cutVec,obs,labels,G,max_eq_left hR1]
  simp_rw [hG]
  apply tail_tri _ _ _ (S n) hn'.le
  have hflip (x : Config d (k+n)) := dist_comm (impulses k K (Kl j) f T tν n x) (S n x)
  simp_rw [hflip]
  exact hn

#print axioms prob_pi_of_prob
#print axioms far_vec
end KineticRiesz.Pro.Tagged
