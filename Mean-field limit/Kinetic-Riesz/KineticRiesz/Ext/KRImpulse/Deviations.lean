module
public import KineticRiesz.Ext.KRImpulse.Vector
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SchwartzMap BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
  {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ} {f₀ : Phase d → ℝ}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
  {s CK : ℝ} {tν : Fin m → ℝ}
variable {μ : Measure C(Icc (0:ℝ) T, Hq d q)} [IsProbabilityMeasure μ]
  {ζN : (n : ℕ) → Config d (k+n) → C(Icc (0:ℝ) T, Hq d q)}

variable {I : (Config d k × C(Icc (0:ℝ) T, Hq d q)) → (Fin k → VelSpace d T m)} {R : Phase d → VelSpace d T m →L[ℝ] TagSpace d T m} {C : ℝ}

theorem impulse_bounded (hf : IsProbDensity f₀)
    (hX : letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
      TendstoInDistribution (fun n Z => (obs k ζN n Z,impulses k K K f T tν n Z)) atTop
        (fun x => (x,I x)) (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ))
    (i : Fin k) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, prodLaw f₀ (k+n)
      {Z | b ≤ ‖JN K K f T tν Z (Fin.castAdd n i)‖} ≤ ε := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
  exact norm_bounded (hX.continuous_comp ((continuous_apply i).comp continuous_snd)) ε he

theorem dev_limit (hf : IsProbDensity f₀)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)
    (hX : letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
      TendstoInDistribution (fun n Z => (obs k ζN n Z,impulses k K K f T tν n Z)) atTop
        (fun x => (x,I x)) (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ))
    (hC : 0 ≤ C) (hm : Measurable (Function.uncurry fun z v => R z v))
    (hl : ∀ z v w, ‖R z v - R z w‖ ≤ C * ‖v-w‖)
    (ha : ∀ i : Fin k, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | ε ≤ ‖devN K hc k tν n Z i - R (Z (Fin.castAdd n i))
        (JN K K f T tν Z (Fin.castAdd n i))‖}) atTop (𝓝 0)) :
    letI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
    TendstoInDistribution (fun n Z => (labels k n Z,ζN n Z,devN K hc k tν n Z)) atTop
      (fun x => (x.1,x.2,predicted R x.1 (I x)))
      (fun n => prodLaw f₀ (k+n)) ((prodLaw f₀ k).prod μ) := by
  haveI := fun N => LaneE.prodLaw_isProbabilityMeasure hf N
  have ht := predicted_limit hf hX hC hm hl
  refine slutsky_varying _ _ ht ?_ ?_
  · intro ε he
    let S (n : ℕ) (i : Fin k) := {Z : Config d (k+n) |
      ε ≤ ‖devN K hc k tν n Z i - R (Z (Fin.castAdd n i))
        (JN K K f T tν Z (Fin.castAdd n i))‖}
    have hs' : Tendsto (fun n => ∑ i, prodLaw f₀ (k+n) (S n i)) atTop (𝓝 0) := by
      simpa [S] using tendsto_finsetSum Finset.univ (fun i _ => ha i ε he)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs'
      (fun _ => bot_le) fun n => ?_
    refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le _ (S n))
    intro Z hZ
    by_contra hn
    rw [Set.mem_ofPred_eq] at hZ
    apply not_lt_of_ge hZ
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub,sub_self,norm_zero,max_lt_iff]
    refine ⟨he,he,(pi_norm_lt_iff he).2 fun i => ?_⟩
    exact lt_of_not_ge fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩)
  · intro n
    exact (hX.forall_aemeasurable n).fst.fst.prodMk
      ((hX.forall_aemeasurable n).fst.snd.prodMk
        (devN_measurable K hc hK2 hKb hs k tν n).aemeasurable)

#print axioms impulse_bounded
#print axioms dev_limit
end KineticRiesz.Pro.Tagged
