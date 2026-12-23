module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactSetup
public import KineticRiesz.Impl.LaneH.SlowUltra.MixEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.MixDominance
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneH
open KineticRiesz.Impl.LaneD InformationTheory
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

def CompactStage.Q {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (t : CompactStage hd s f G₀ k ε) (N : ℕ) : Measure (Config d N) :=
  mixtureProduct (t.π.prod fairBool) (gBr hd t.sol t.h) N

theorem CompactStage.prob_cont_compact {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (t : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d) (hG : IsProbDensity G₀) :
    ∀ᵐ w ∂(t.π.prod fairBool), IsProbDensity (gBr hd t.sol t.h w) ∧
      ContDiff ℝ ∞ (gBr hd t.sol t.h w) ∧ HasCompactSupport (gBr hd t.sol t.h w) := by
  have := t.hπ
  have : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hQ := endpoint_branch_probability hd hs hsd t.hpos t.π
    (ae_of_all _ fun w => G4b.isProbDensity_gZero t.hL hG t.hℓ w) t.hsol
  have hS : ∀ᵐ w ∂t.π, ∀ b : Bool, ContDiff ℝ ∞ (gBr hd t.sol t.h (w,b)) ∧
      HasCompactSupport (gBr hd t.sol t.h (w,b)) := by
    filter_upwards [t.hsol,t.hKs] with w hw hK b
    have ht : -t.h ≤ t.h := by linarith [t.hpos]
    cases b
    · simp only [gBr,Bool.false_eq_true,ite_false]
      exact ⟨SpatialDecay.contDiff_slice ⟨le_rfl,ht⟩ hw.1.smooth,t.hK.of_isClosed_subset isClosed_closure hK.1⟩
    · simp only [gBr,ite_true]
      exact ⟨(SpatialDecay.contDiff_slice ⟨ht,le_rfl⟩ hw.1.smooth).comp (phaseIso (swapIso hd)).contDiff,
        t.hK.of_isClosed_subset isClosed_closure hK.2⟩
  have hSp := (Measure.quasiMeasurePreserving_fst (μ := t.π) (ν := fairBool)).ae hS
  filter_upwards [hQ,hSp] with w hw hws
  exact ⟨hw,hws w.2⟩

theorem CompactStage.raw_facts {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (t : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (hG : IsProbDensity G₀) (hf : IsProbDensity f) (hfm : Measurable f) (hε : 0 ≤ ε) :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      (∀ N, IsProbabilityMeasure (t.Q N)) ∧
      (∀ N, IsSymmetric (t.Q N)) ∧
      (∀ N, t.Q N ≤ (C^N : ℝ≥0) • prodLaw f N) ∧
      (∀ N, klDiv (t.Q N) (prodLaw f N) ≤ ENNReal.ofReal (N*Real.log C)) ∧
      (∀ N (i : Fin N), (t.Q N).map (fun Z => Z i) ≤ ENNReal.ofReal (1+ε) • densMeas f) ∧
      (∀ j ≤ k, ∀ n, klDiv (marg j n (t.Q (j+n))) (prodLaw f j) ≤ ENNReal.ofReal ε) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
         ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f| ∂(t.Q N) ≤ ENNReal.ofReal (ε+δ)) := by
  have := t.hπ
  have : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let μ := t.π.prod fairBool
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let g := gBr hd t.sol t.h
  have hgm : Measurable (Function.uncurry g) := measurable_g_joint hd t.hpos.le t.hsolM
  have hGm := t.prob_cont_compact hs hsd hG
  have hP : ∀ᵐ w ∂μ, IsProbDensity (g w) := hGm.mono fun _ h => h.1
  have hπg (n : ℕ) : Measurable (fun w => prodLaw (g w) n) := measurable_pi_densMeas hgm n
  let C : ℝ≥0 := ⟨max 1 t.C,zero_le_one.trans (le_max_left _ _)⟩
  have hC : 1 ≤ C := le_max_left _ _
  have hC₂ : t.C ≤ (C:ℝ) := le_max_right _ _
  have hdom : ∀ᵐ w ∂μ, IsProbDensity (g w) ∧ ∀ z, g w z ≤ (C:ℝ) * f z := by
    have htmp := (Measure.quasiMeasurePreserving_fst (μ := t.π) (ν := fairBool)).ae t.hC
    filter_upwards [hP,htmp] with w hw hW
    refine ⟨hw,fun z => le_trans ?_ (mul_le_mul_of_nonneg_right hC₂ (hf.1 z))⟩
    rcases w with ⟨p,b⟩
    cases b
    · simpa [g,gBr] using (hW z).1
    · simpa [g,gBr] using (hW z).2
  refine ⟨C,hC,fun n => mixtureProduct_probability μ hP n (hπg n),
    fun n => mixtureProduct_symmetric μ hP n (hπg n),
    fun n => mixtureProduct_le_of_dom μ hf hfm n hgm (hπg n) hdom,
    fun n => mixtureProduct_entropy_of_dom μ hf hfm hC n hgm (hπg n) hdom,
    fun n i => mixtureProduct_eval_le μ hP n i hgm (hπg n) hfm (by positivity) t.hmean,?_,?_⟩
  · intro j hj n
    rw [CompactStage.Q,mixtureProduct_marg μ hP j n hπg]
    exact compact_stage_lower_KL t hs hsd hf (ae_of_all _ fun w =>
      G4b.isProbDensity_gZero t.hL hG t.hℓ w) j hj
  · intro δ hδ
    exact mixture_energy_large hd hs hsd μ hgm (hGm.mono fun _ h => ⟨h.1,h.2.1.continuous,h.2.2⟩)
      t.hEM _ hε (by simpa only [Real.enorm_eq_ofReal_abs] using t.hE) δ hδ
end KineticRiesz.Impl.LaneH.SlowUltra
