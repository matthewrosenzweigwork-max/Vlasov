module
public import KineticRiesz.Ext.KRFluct.Paths
public import KineticRiesz.Frozen.LaneC.ThmMain
public import KineticRiesz.Impl.LaneC.ThmMain

/-! Reuse the full corrected laws and the time-integrated clause of prop:criterion. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open KineticRiesz.Pro.MainC KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {q : ℝ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem realTest_toE (g : Phase d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g)
    (y : Phase d) : realTest g hg hgc (toE d y) = (g y : ℂ) := by
  change (g ((toE d).symm (toE d y)) : ℂ) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem emp_survive (hq : (d : ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {Z : Config d N}
    (hS : SurvivesUniquelyOn (newtonField K) T Z)
    (t : Icc (0:ℝ) T) (g : Phase d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    pairing ((zeta hq hf hsol N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc)
      = initFluct (f t) N g (particlePath (newtonField K) T Z t) := by
  classical
  rw [KineticRiesz.Fluct.pairing, zeta_distr, empFluct, ite_eq_left hS]
  simp only [realTest_toE, ← Complex.ofReal_mul, integral_complex_ofReal,
    ← Complex.ofReal_sub, ← Complex.ofReal_sum, ← Complex.ofReal_inv, Complex.ofReal_re,
    initFluct]

theorem initial_linearization (hq : (d : ℝ) < q) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    {Q : (N : ℕ) → Measure (Config d N)}
    (hsurv : Tendsto (fun N => Q N {Z | ¬ SurvivesOn (newtonField K) T Z}) atTop (𝓝 0))
    (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgc : HasCompactSupport g) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => Q N {Z | ε ≤ |pairing
      ((zeta hq hf hsol N Z ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ))
        (realTest g hg hgc) - initFluct f₀ N g Z|}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsurv (fun _ => bot_le)
  intro N
  apply measure_mono
  intro Z
  simp only [mem_ofPred_eq]
  intro he hS
  have hU : SurvivesUniquelyOn (newtonField K) T Z := (survivesUniquelyOn_iff ((N:ℝ)-1)⁻¹ hK2 hKb hs T Z).mpr hS
  have hZ : particlePath (newtonField K) T Z ⟨0,le_rfl,T.2⟩ = Z := by
    rw [particlePath, dite_eq_left hU]
    exact hU.choose_spec.1.1
  rw [emp_survive hq hf hsol hU, hZ] at he
  change ε ≤ |initFluct (f 0) N g Z - initFluct f₀ N g Z| at he
  rw [Glaeser.f_zero_eq hf hsol T.2,
    sub_self, abs_zero] at he
  exact (not_le_of_gt hε) he

theorem integral_transfer (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (G : (N : ℕ) → ℝ × Config d N → ℝ) (hm : ∀ N, Measurable (G N)) (hp : ∀ N p, 0 ≤ G N p)
    (hG : Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z))
        ∂(prodLaw (f t) N)) atTop (𝓝 0)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun N => Q N {Z | ε ≤ ∫⁻ t in Icc (0 : ℝ) T,
        (if h : t ∈ Icc (0 : ℝ) T then
          ENNReal.ofReal (G N (t, particlePath (newtonField K) T Z ⟨t, h⟩))
        else 0)}) atTop (𝓝 0) := by
  have ht : ENNReal.ofReal T < vlasovTStar K w f₀ := by simpa using hT
  obtain ⟨u, Ψ, hu, huniq, hc⟩ :=
    KineticRiesz.prop_criterion hd K s hs hK2 CK hKb hr w f₀ hw hf T hT0 ht Q
      (fun _ => inferInstance) hQ
  obtain ⟨a₀,Ca,ha₀⟩ := (isLengthAdmissible_iff.mp hf).2.2.2
  obtain ⟨Z,hZ,-⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique
    (T := T) hd hK2 hs hKb hr hw hu
  obtain ⟨χ,hχ⟩ := radial_exists d
  obtain ⟨ψ,hψ⟩ := scoreCutoff_exists
  refine (hc (corrected_laws (T := T) hd hK2 hs hKb hr hw hf ha₀ hT0 ht hu hZ hχ hψ)).2
    G hm hp ?_ ε hε
  refine hG.congr' (Eventually.of_forall fun N => ?_)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  rw [(huniq f Φ hsol t ht').1]

#print axioms integral_transfer
#print axioms initial_linearization
end KineticRiesz.Pro.Fluct
