module
public import KineticRiesz.Ext.FTime.Tails
public import KineticRiesz.Ext.KRFluct.Transfer
public import KineticRiesz.Frozen.LaneE.ClampT

/-! Uniform probability bounds for extended-valued nonnegative time integrals. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem particle_clamp_continuous (K : Pos d → Pos d) (T : ℝ≥0) (Z : Config d N) :
    Continuous fun t : ℝ => particlePath (newtonField K) T Z (clampT T t) := by
  classical
  have hc : Continuous (particlePath (newtonField K) T Z) := by
    unfold particlePath
    split
    · rename_i h
      exact continuousOn_iff_continuous_domRestrict.mp
        (IsCFSolution.continuousOn h.choose_spec.1)
    exact continuous_const
  exact hc.comp (continuous_projIcc (h := T.2))

theorem transfer_tight (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (prodLaw f₀))
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (G : (N : ℕ) → ℝ × Config d N → ℝ≥0∞) (hm : ∀ N, Measurable (G N))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hG : ∀ᶠ N in atTop, (∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, G N (t, Z)
        ∂(prodLaw (f t) N)) ≤ B) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N in atTop, Q N {Z | ENNReal.ofReal M <
      ∫⁻ t in Icc (0:ℝ) T,
        G N (t, particlePath (newtonField K) T Z (clampT T t))} ≤ ε := by
  let F := fun (N : ℕ) (Z : Config d N) (t : ℝ) =>
    G N (t, particlePath (newtonField K) T Z (clampT T t))
  have hF (N : ℕ) (Z : Config d N) : Measurable (F N Z) :=
    (hm N).comp (measurable_id.prodMk (particle_clamp_continuous K T Z).measurable)
  refine tail_lift (μ := volume.restrict (Icc (0:ℝ) T)) hF ?_ ε hε
  intro a ha hat k
  let b := fun N => ENNReal.ofReal (a N)
  let C := fun (N : ℕ) (p : ℝ × Config d N) => min (b N * G N p) (k N : ℝ≥0∞)
  let U := fun (N : ℕ) (p : ℝ × Config d N) => (C N p).toReal
  have hU (N : ℕ) (p : ℝ × Config d N) : ENNReal.ofReal (U N p) = C N p :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _))
  have hu (N : ℕ) : Measurable (U N) :=
    ((measurable_const.mul (hm N)).min measurable_const).ennreal_toReal
  have hut : Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
      ENNReal.ofReal (U N (t,Z)) ∂prodLaw (f t) N) atTop (𝓝 0) := by
    have hb : Tendsto b atTop (𝓝 0) := by simpa [b] using ENNReal.tendsto_ofReal hat
    have hbt : Tendsto (fun N => b N * B) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hb (Or.inr hB)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbt (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hG] with N hN
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hN (bot_le : 0 ≤ b N))
    rw [← lintegral_const_mul' _ _ (show b N ≠ ⊤ from ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun t => ?_
    rw [← lintegral_const_mul' _ _ (show b N ≠ ⊤ from ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun Z => ?_
    rw [hU]
    exact min_le_left _ _
  refine (integral_transfer hd hK2 hs hKb hr hw hf hT0 hT hQ hsol
    U hu (fun _ _ => ENNReal.toReal_nonneg) hut 1 one_pos).congr'
    (Eventually.of_forall fun N => ?_)
  congr 1
  ext Z
  simp only [mem_ofPred_eq]
  have he : (∫⁻ t in Icc (0:ℝ) T, if h : t ∈ Icc (0:ℝ) T then
          ENNReal.ofReal (U N (t, particlePath (newtonField K) T Z ⟨t,h⟩)) else 0) =
      ∫⁻ t in Icc (0:ℝ) T, min (b N * F N Z t) (k N:ℝ≥0∞) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [ht,dif_pos,hU,C,F,KineticRiesz.Fluct.clampT]
    rw [projIcc_of_mem (show (0:ℝ) ≤ T from T.2) ht]
  rw [he]

#print axioms transfer_tight
end KineticRiesz.Pro.Fluct
