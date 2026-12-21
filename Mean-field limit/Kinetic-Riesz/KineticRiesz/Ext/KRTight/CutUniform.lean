module
public import KineticRiesz.Ext.KRTight.CutRecord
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

variable {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
variable (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)
  (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl) (hφ : IsTestFamily ψ Kl φ)
  (j : ℕ) {R : ℝ} (hR : 0 < R)

include hc hψ hl hφ hR in
theorem cut_modulus {A : Set (Phase d × C(Icc (0:ℝ) T,Hq d q))}
    (ha : IsCompact A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ z ζ, (z,ζ) ∈ A → ∀ t : Icc (0:ℝ) T, ∀ x : Pos d,
      dist x (Zf t ⟨0,le_rfl,T.2⟩ z).1 < δ →
      dist (taggedCutForce hc hψ hl hφ j hR (z,ζ) t) (cutValue φ j R (ζ t) x) < ε := by
  let F := fun p : (Phase d × C(Icc (0:ℝ) T,Hq d q)) × Icc (0:ℝ) T =>
    (p.1.2 p.2, (Zf p.2 ⟨0,le_rfl,T.2⟩ p.1.1).1)
  have he : Continuous (fun p : (Phase d × C(Icc (0:ℝ) T,Hq d q)) × Icc (0:ℝ) T =>
      p.1.2 p.2) := by fun_prop
  have hf : Continuous F := he.prodMk
    (hc.comp (continuous_snd.prodMk
      ((continuous_const (y := (⟨0,le_rfl,T.2⟩ : Icc (0:ℝ) T))).prodMk continuous_fst.fst))).fst
  have hK := (ha.prod (isCompact_univ (X := Icc (0:ℝ) T))).image hf
  have hV := cutValue_continuous (q := q) hψ hl hφ j hR
  obtain ⟨δ,hδ,h⟩ := Metric.mem_uniformity_dist.mp (hK.uniformContinuousAt_of_continuousAt
    _ (fun _ _ => hV.continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨δ,hδ,fun z ζ hz t x hx => ?_⟩
  exact @h (F ((z,ζ),t)) (ζ t,x) (by
    rw [Prod.dist_eq]
    exact max_lt (by simp [F,hδ]) (by simpa only [F,dist_comm] using hx))
    ⟨((z,ζ),t),⟨hz,mem_univ _⟩,rfl⟩

include hc hψ hl hφ hR in
theorem sample_estimate (tν : Fin m → ℝ) {A : Set (Phase d × C(Icc (0:ℝ) T,Hq d q))}
    (ha : IsCompact A) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ t : Icc (0:ℝ) T, IsProbDensity (f t)) :
    ∃ δ > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ Z : Config d N, ∀ i : Fin N,
      ∀ ζ : C(Icc (0:ℝ) T,Hq d q),
      (∀ t ξ, ((ζ t : Hq d q) : 𝓢'(PhaseE d,ℂ)) ξ = empFluct K f T N Z t ξ) →
      (Z i,ζ) ∈ A → (∀ t : Icc (0:ℝ) T, dist (particlePath (newtonField K) T Z t i).1
        (Zf t ⟨0,le_rfl,T.2⟩ (Z i)).1 < δ) →
      dist (taggedImpulse hc hψ hl hφ j hR tν (Z i,ζ))
        (JCutN K (Kl j) ψ R f T tν Z i) < ε := by
  classical
  let L := impulseL d T tν
  obtain ⟨a,ha',haL⟩ := Metric.uniformContinuous_iff.mp L.uniformContinuous ε hε
  obtain ⟨δ,hδ,hU⟩ := cut_modulus hc hψ hl hφ j hR ha (show 0 < a/4 by positivity)
  obtain ⟨C,hC⟩ := (hl j).2.1 0
  have hb (y : Pos d) : ‖Kl j y‖ ≤ C := by simpa only [norm_iteratedFDeriv_zero] using hC y
  have hlim : Tendsto (fun N : ℕ => (Real.sqrt N)⁻¹ * (C+C)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mul_const (C+C)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 2,hlim.eventually (gt_mem_nhds (by positivity : 0 < a/4))]
    with N hN hN'
  intro Z i ζ hζ hz hx
  let W := taggedCutForce hc hψ hl hφ j hR (Z i,ζ)
  change dist (L W) _ < ε
  by_cases hs : SurvivesUniquelyOn (newtonField K) T Z
  · let V : C(Icc (0:ℝ) T,Pos d) :=
      ⟨_, cutCentered_cont hψ hl hφ j hR hf hN Z i hs ζ hζ⟩
    rw [JCutN_eq tν R Z i hs V (fun _ => rfl)]
    apply haL
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ a/2 by positivity)).2 ?_)
      (half_lt_self ha')
    intro t
    let X := particlePath (newtonField K) T Z t
    have he : V t = cutValue φ j R (ζ t) (X i).1 + cutCorrection (Kl j) ψ R X i :=
      cutForce_pair hψ hl hφ j hR hf hN Z i hs ζ hζ t
    rw [he]
    refine (dist_triangle _ (cutValue φ j R (ζ t) (X i).1) _).trans ?_
    rw [dist_self_add_right]
    have h1 : dist (W t) (cutValue φ j R (ζ t) (X i).1) < a/4 :=
      hU _ _ hz t _ (hx t)
    have h2 := (cutCorrection_le hb hψ R hN X i).trans hN'.le
    linarith
  · have hW : W = 0 := by
      ext t c
      change (((ζ t : Hq d q) : 𝓢'(PhaseE d,ℂ))
        (φ j R (Zf t ⟨0,le_rfl,T.2⟩ (Z i)).1 c)).re = 0
      rw [hζ,empFluct,ite_eq_right hs,Complex.zero_re]
    have hJ : JCut K (Kl j) ψ R f T Z i = 0 := by
      funext t
      simp [JCut,hs]
    have hp : JCutPath K (Kl j) ψ R f T Z i = 0 := by
      unfold JCutPath
      split
      · exact ContinuousMap.ext (fun t => congrFun hJ t)
      · rfl
    rw [hW,map_zero,JCutN,hp]
    have hv : velRecord tν (0 : C(Icc (0:ℝ) T,Pos d)) = 0 := by
      have e := velRecord_add tν (0 : C(Icc (0:ℝ) T,Pos d)) 0
      rw [zero_add] at e
      exact add_left_cancel ((add_zero _).trans e).symm
    rwa [hv,dist_self]

#print axioms cut_modulus
#print axioms sample_estimate
end KineticRiesz.Pro.Tagged
