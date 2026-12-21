module

public import KineticRiesz.Ext.KRField.Path
public import KineticRiesz.Ext.KRField.Schwartz

/-! Every path cluster point has the same finite-dimensional laws.
Use the initial convergence exactly for finite tuples of real compact tests.
Pass to a general Schwartz test using single-time contiguity. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter ProbabilityTheory MeasureTheory Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d : ℕ} {q : ℝ} {T : ℝ≥0} {K : Pos d → Pos d}
  {w f₀ : Phase d → ℝ} {s CK : ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
  {ζN : (N : ℕ) → Config d N → C(Icc (0 : ℝ) T, Hq d q)}
  {l r : Filter ℕ} [l.NeBot] [r.NeBot]
  {μ ν : Measure C(Icc (0 : ℝ) T, Hq d q)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def fieldVector {m : ℕ} (t : Fin m → Icc (0 : ℝ) T) (φ : Fin m → 𝓢(PhaseE d, ℂ))
    (ξ : C(Icc (0 : ℝ) T, Hq d q)) (k : Fin m) :=
  pairing ((ξ (t k) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ k)

theorem fieldVector_cont {m : ℕ} (t : Fin m → Icc (0 : ℝ) T) (φ : Fin m → 𝓢(PhaseE d, ℂ)) :
    Continuous (fieldVector (q := q) t φ) := continuous_pi (fun _ => continuous_eval_pair _ _)

theorem initial_law_eq
    (hinit : ∀ (m : ℕ) (g : Fin m → Phase d → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) → (∀ k, HasCompactSupport (g k)) →
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (Y : Ω₀ → (Fin m → ℝ)),
        TendstoInDistribution (fun N Z k => initFluct f₀ N (g k) Z) atTop Y Q P₀)
    (h0 : ∀ (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g), ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N g Z|}) atTop (𝓝 0))
    (hl : l ≤ atTop) (hr : r ≤ atTop)
    (hμ : TendstoInDistribution ζN l id Q μ) (hν : TendstoInDistribution ζN r id Q ν)
    (m : ℕ) (g : Fin m → Phase d → ℝ)
    (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) (hgc : ∀ k, HasCompactSupport (g k)) :
    let F := fieldVector (q := q) (T := T) (m := m) (fun _ => ⟨0, le_rfl, T.2⟩)
      (fun k => realTest (g k) (hg k) (hgc k))
    μ.map F = ν.map F := by
  intro F
  have hF : Continuous F := fieldVector_cont _ _
  obtain ⟨Ω₀,m₀,P₀,hP₀,Y,hY⟩ := hinit m g hg hgc
  have hW := slutsky_varying (fun N => F ∘ ζN N) Y hY
    (finite_tail (μ := Q) (X := fun N Z k => initFluct f₀ N (g k) Z) (Y := fun N => F ∘ ζN N)
      (fun k => h0 (g k) (hg k) (hgc k))) (hμ.continuous_comp hF).forall_aemeasurable
  have key {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
      {P : Measure C(Icc (0 : ℝ) T, Hq d q)} [IsProbabilityMeasure P]
      (hp : TendstoInDistribution ζN l id Q P) : P.map F = P₀.map Y := by
    have hw : TendstoInDistribution (fun N => F ∘ ζN N) l Y Q P₀ :=
      ⟨hW.forall_aemeasurable,hW.aemeasurable_limit,hW.tendsto.mono_left hl⟩
    exact tendstoInDistribution_unique _ (hp.continuous_comp hF) hw
  exact (key hl hμ).trans (key hr hν).symm

theorem compact_law_eq
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (hc : ContiguousTo Q (fun N => prodLaw f₀ N))
    (hinit : ∀ (m : ℕ) (g : Fin m → Phase d → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) → (∀ k, HasCompactSupport (g k)) →
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (Y : Ω₀ → (Fin m → ℝ)),
        TendstoInDistribution (fun N Z k => initFluct f₀ N (g k) Z) atTop Y Q P₀)
    (h0 : ∀ (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g), ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N g Z|}) atTop (𝓝 0))
    (hlin : ∀ (t : Icc (0 : ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g) (G : Icc (0 : ℝ) t → Phase d → ℝ),
        BackwardSolves K T (fun t => f t) Zf t g G →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N (G ⟨0, le_rfl, t.2.1⟩) Z|}) atTop (𝓝 0))
    (hl : l ≤ atTop) (hr' : r ≤ atTop)
    (hμ : TendstoInDistribution ζN l id Q μ) (hν : TendstoInDistribution ζN r id Q ν)
    (m : ℕ) (t : Fin m → Icc (0 : ℝ) T) (g : Fin m → Phase d → ℝ)
    (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) (hgc : ∀ k, HasCompactSupport (g k)) :
    let F := fieldVector (q := q) t (fun k => realTest (g k) (hg k) (hgc k))
    μ.map F = ν.map F := by
  intro F
  have hF : Continuous F := fieldVector_cont _ _
  have hL := c2_of_linearization hd hK2 hs hKb hr hw hf hT hsol hZ hc hl hμ h0 hlin
  have hR := c2_of_linearization hd hK2 hs hKb hr hw hf hT hsol hZ hc hr' hν h0 hlin
  have hboth (k : Fin m) :
      ∃ (u : ℕ → Phase d → ℝ) (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j))
        (huc : ∀ j, HasCompactSupport (u j)),
        let U := fun j ξ => fieldVector (q := q) (T := T) (m := 1) (fun _ => ⟨0, le_rfl, T.2⟩)
          (fun _ => realTest (u j) (hu j) (huc j)) ξ 0
        TendstoInMeasure μ U atTop (fun ξ => F ξ k) ∧
        TendstoInMeasure ν U atTop (fun ξ => F ξ k) := by
    obtain ⟨G,hG,hGu,⟨u,hu,huc,huL⟩,hU⟩ := hL (t k) (g k) (hg k) (hgc k)
    obtain ⟨G',hG',_,_,hU'⟩ := hR (t k) (g k) (hg k) (hgc k)
    rw [hGu G' hG'] at hU'
    exact ⟨u,hu,huc,hU u hu huc huL,hU' u hu huc huL⟩
  choose u hu huc huP using hboth
  let U := fun j => fieldVector (q := q) (T := T) (m := m) (fun _ => ⟨0, le_rfl, T.2⟩)
    (fun k => realTest (u k j) (hu k j) (huc k j))
  exact map_eq_of_approx (F := U) (fun _ => fieldVector_cont _ _) hF
    (fun j => initial_law_eq hinit h0 hl hr' hμ hν m (fun k => u k j)
      (fun k => hu k j) (fun k => huc k j)) (fun k => (huP k).1) (fun k => (huP k).2)

#print axioms initial_law_eq
#print axioms compact_law_eq

/-- C1 from path tightness, empirical linearization and the fixed-time laws of line 233. -/
theorem c1_of_linearization
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (hc : ContiguousTo Q (fun N => prodLaw f₀ N))
    (hinit : ∀ (m : ℕ) (g : Fin m → Phase d → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) → (∀ k, HasCompactSupport (g k)) →
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (Y : Ω₀ → (Fin m → ℝ)),
        TendstoInDistribution (fun N Z k => initFluct f₀ N (g k) Z) atTop Y Q P₀)
    (h0 : ∀ (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g), ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N g Z|}) atTop (𝓝 0))
    (hlin : ∀ (t : Icc (0 : ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g) (G : Icc (0 : ℝ) t → Phase d → ℝ),
        BackwardSolves K T (fun t => f t) Zf t g G →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N (G ⟨0, le_rfl, t.2.1⟩) Z|}) atTop (𝓝 0))
    (hft : ∀ t : Icc (0 : ℝ) T, IsProbDensity (f t))
    (hζ : ∀ N Z t φ, ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ)
    (hm : ∀ N, AEMeasurable (ζN N) (Q N))
    (hat : ∀ N t, AEMeasurable (fun Z => particlePath (newtonField K) T Z t) (Q N))
    (hct : ∀ t : Icc (0 : ℝ) T,
      ContiguousTo (fun N => lawAt (newtonField K) T (Q N) t) (fun N => prodLaw (f t) N))
    (htight : IsTightMeasureSet (range (fun N => (Q N).map (ζN N)))) :
    ∃ (μ : Measure C(Icc (0 : ℝ) T, Hq d q)) (_ : IsProbabilityMeasure μ),
      TendstoInDistribution ζN atTop id Q μ := by
  apply path_limit_of_tight_unique hm htight
  intro l r _ _ hl hr' μ ν _ _ hμ hν
  obtain ⟨t,φ,_,hsep⟩ := measure_eq_of_fidi_rational_tests d q T
  refine hsep μ ν inferInstance inferInstance ?_
  intro n j k
  choose u hu huc hlim using fun i : Fin n =>
    schwartz_approximation (t (j i)) (φ (k i)) (hft _) hζ (fun N => hat N _) (hct _)
  let F := fieldVector (q := q) (fun i => t (j i)) (fun i => φ (k i))
  let U := fun a => fieldVector (q := q) (fun i => t (j i))
    (fun i => realTest (u i a) (hu i a) (huc i a))
  change μ.map F = ν.map F
  refine map_eq_of_approx (F := U) (fun _ => fieldVector_cont _ _) (fieldVector_cont _ _) ?_
    (fun i => hlim i hl μ hμ) (fun i => hlim i hr' ν hν)
  exact fun a => compact_law_eq hd hK2 hs hKb hr hw hf hT hsol hZ hc hinit h0 hlin
    hl hr' hμ hν n (fun i => t (j i)) (fun i => u i a)
      (fun i => hu i a) (fun i => huc i a)

#print axioms c1_of_linearization
end KineticRiesz.Pro.Fluct
