module

public import KineticRiesz.Ext.KRField.Slutsky
public import KineticRiesz.Ext.KRField.CLT
public import KineticRiesz.Ext.KRField.Fidi
public import KineticRiesz.Frozen.LaneE.RealTest
public import KineticRiesz.Frozen.LaneE.LinBackwardExistsUnique

/-! Finite joint laws for the frozen fluctuation path. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter ProbabilityTheory MeasureTheory Topology Set SchwartzMap BesselPotentialSpace
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem finite_tail {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Ω n → ι → ℝ}
    (h : ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {x | ε ≤ |Y n x i - X n x i|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {x | ε ≤ ‖Y n x - X n x‖}) atTop (𝓝 0) := by
  intro ε hε
  let S (n : ℕ) (i : ι) := {x | ε ≤ |Y n x i - X n x i|}
  have hs : Tendsto (fun n => ∑ i, μ n (S n i)) atTop (𝓝 0) := by
    simpa [S] using tendsto_finsetSum Finset.univ (fun i _ => h i ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => bot_le) (fun n => ?_)
  refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le (μ n) (S n))
  intro x hx
  by_contra hne
  exact not_lt_of_ge hx ((pi_norm_lt_iff hε).2 fun i => by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact lt_of_not_ge fun hi => hne (mem_iUnion.mpr ⟨i, hi⟩))

variable {d : ℕ} {q : ℝ} {T : ℝ≥0} {K : Pos d → Pos d}
  {w f₀ : Phase d → ℝ} {s CK : ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
  {ζN : (N : ℕ) → Config d N → C(Icc (0 : ℝ) T, Hq d q)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : Ω → C(Icc (0 : ℝ) T, Hq d q)}

theorem continuous_eval_pair (t : Icc (0 : ℝ) T) (φ : 𝓢(PhaseE d, ℂ)) :
    Continuous fun ξ : C(Icc (0 : ℝ) T, Hq d q) =>
      pairing ((ξ t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ :=
  Complex.continuous_re.comp ((continuous_toDistr_apply d q _).comp (continuous_eval_const _))

theorem iid_path_law (hf : IsProbDensity f₀)
    (hpath : TendstoInDistribution ζN atTop ζ Q P) (hQ : ∀ N, Q N = prodLaw f₀ N)
    {m : ℕ} (t : Fin m → Icc (0 : ℝ) T) (φ : Fin m → 𝓢(PhaseE d, ℂ))
    (g : Fin m → Phase d → ℝ) (hg : ∀ k, Continuous (g k))
    (hgc : ∀ k, ∃ C, ∀ z, ‖g k z‖ ≤ C)
    (happrox : ∀ k, ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
      |pairing ((ζN N Z (t k) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ k) - initFluct f₀ N (g k) Z|})
      atTop (𝓝 0)) :
    P.map (fun ω => WithLp.toLp 2 (fun k =>
      pairing ((ζ ω (t k) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ k))) =
      multivariateGaussian 0 (Matrix.of fun k l => fluctCov f₀ (g k) (g l)) := by
  have hQ' : Q = (fun N => prodLaw f₀ N) := funext hQ
  subst Q
  let F : C(Icc (0 : ℝ) T, Hq d q) → Fin m → ℝ := fun ξ k =>
    pairing ((ξ (t k) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ k)
  have hFc : Continuous F := continuous_pi fun k => continuous_eval_pair _ _
  have hF := hpath.continuous_comp hFc
  have hCLT := (initFluct_prodLaw_clt hf g hg hgc).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))
  have hS := slutsky_varying (fun N => F ∘ ζN N) _ hCLT
    (finite_tail (X := fun N Z k => initFluct f₀ N (g k) Z)
      (Y := fun N => F ∘ ζN N) happrox) hF.forall_aemeasurable
  have hc := PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)
  have hp := tendstoInDistribution_unique _ (hF.continuous_comp hc) (hS.continuous_comp hc)
  exact hp.trans Measure.map_id

/-- Exact C3 from C1 and scalar linearization at each backward test. -/
theorem c3_of_linearization
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (hpath : TendstoInDistribution ζN atTop ζ Q P)
    (hlin : ∀ (t : Icc (0 : ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
        (hgc : HasCompactSupport g) (G : Icc (0 : ℝ) t → Phase d → ℝ),
        BackwardSolves K T (fun t => f t) Zf t g G →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤
          |pairing ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc) -
          initFluct f₀ N (G ⟨0, le_rfl, t.2.1⟩) Z|}) atTop (𝓝 0)) :
    ((∀ N, Q N = prodLaw f₀ N) →
        ∀ (m : ℕ) (t : Fin m → Icc (0 : ℝ) T) (g : Fin m → Phase d → ℝ)
          (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) (hgc : ∀ k, HasCompactSupport (g k)),
          ∃ G : (k : Fin m) → Icc (0 : ℝ) (t k) → Phase d → ℝ,
            (∀ k, BackwardSolves K T (fun t => f t) Zf (t k) (g k) (G k) ∧
              ∀ G', BackwardSolves K T (fun t => f t) Zf (t k) (g k) G' → G' = G k) ∧
            (Matrix.of fun k l =>
              fluctCov f₀ (G k ⟨0, le_rfl, (t k).2.1⟩) (G l ⟨0, le_rfl, (t l).2.1⟩)).PosSemidef ∧
            P.map (fun ω => WithLp.toLp 2 (fun k =>
                pairing ((ζ ω (t k) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest (g k) (hg k) (hgc k)))) =
              multivariateGaussian 0 (Matrix.of fun k l =>
                fluctCov f₀ (G k ⟨0, le_rfl, (t k).2.1⟩) (G l ⟨0, le_rfl, (t l).2.1⟩))) := by
  intro hQ m t g hg hgc
  have hback (k : Fin m) := linBackward_existsUnique hd hK2 hs hKb hr hw hf hT hsol hZ
    (t k) (g k) (hg k) (hgc k)
  choose G hG hGu using fun k => (show ∃ G, BackwardSolves K T (fun t => f t) Zf (t k) (g k) G ∧
    ∀ G', BackwardSolves K T (fun t => f t) Zf (t k) (g k) G' → G' = G from hback k)
  let u (k : Fin m) := G k ⟨0, le_rfl, (t k).2.1⟩
  have hu (k : Fin m) : Continuous (u k) := ((hG k).1 _).continuous
  have hb (k : Fin m) : ∃ C, ∀ z, ‖u k z‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hG k).2.1
    exact ⟨C, fun z => (Real.norm_eq_abs _).trans_le (hC _ z).1⟩
  exact ⟨G, fun k => ⟨hG k, hGu k⟩, fluctCov_posSemidef hf.1 u hu hb,
    iid_path_law hf.1 hpath hQ t (fun k => realTest (g k) (hg k) (hgc k))
      u hu hb (fun k => hlin _ _ _ _ _ (hG k))⟩

#print axioms iid_path_law
#print axioms c3_of_linearization
end KineticRiesz.Pro.Fluct
