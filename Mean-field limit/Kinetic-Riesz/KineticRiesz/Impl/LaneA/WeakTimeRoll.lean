module
public import KineticRiesz.Impl.LaneA.WeakRoll
public import KineticRiesz.Impl.LaneA.ForceCont
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

theorem TrialFlow.push (h : TrialFlow T F Y) (hf : Trial T B M F)
    (hg : Measurable g) (ht : t ∈ Icc 0 T) :
    (density g).map (Y 0 t) = density (delivered Y g t) := by
  have hz := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hmp := h.mp hf ht
  have hΦm := hmp.measurable
  have hΨm := (h.cont t ht 0 hz).measurable
  have hleft (z) : Y t 0 (Y 0 t z) = z := by
    change (Y t 0 ∘ Y 0 t) z = z
    rw [h.chain 0 hz t ht 0 hz,h.refl 0 hz];rfl
  ext A hA
  unfold density delivered
  rw [Measure.map_apply hΦm hA,withDensity_apply _ (hΦm hA),withDensity_apply _ hA,
    ← lintegral_indicator (hΦm hA),← lintegral_indicator hA]
  have hm : Measurable (A.indicator fun z => ENNReal.ofReal ((g ∘ Y t 0) z)) :=
    ((hg.comp hΨm).ennreal_ofReal).indicator hA
  rw [← hmp.lintegral_comp hm]
  congr 1;funext z
  by_cases had : Y 0 t z ∈ A
  · rw [indicator_of_mem had,indicator_of_mem (show z ∈ Y 0 t ⁻¹' A from had),Function.comp_apply,hleft]
  · rw [indicator_of_notMem had,indicator_of_notMem (show z ∉ Y 0 t ⁻¹' A from had)]

/-- Vitali argument adapted from ForceCont to trial fields with a shifted shear.
In this step the transported force is not assumed equal to the trial field. -/
theorem force_time (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hsd : s < (d : ℝ) - 1) (hw : IsAdmissibleWeight w)
    (h : TrialFlow T F Y) (hf : Trial T B M F) (hT : 0 ≤ T)
    (hg : Measurable g) (hfin : IsFiniteMeasure (density g))
    (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc 0 T, Roll (S+t) C D w (delivered Y g t)) :
    ∀ x, ContinuousOn (fun t => vlasovForce K (delivered Y g t) x) (Icc (0 : ℝ) T) := by
  intro x
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  obtain ⟨q, hq1, Bq, hBq, hbdq⟩ := kernel_rpow_weight_bound hd hK2 hKb hsd hw
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  let f := delivered Y g
  let Φ := Y 0
  let μ := density g
  have hpt (t) (ht : t ∈ Icc 0 T) : μ.map (Φ t) =
      volume.withDensity (fun z => ENNReal.ofReal (f t z)) := h.push hf hg ht
  have cont (t) (ht : t ∈ Icc 0 T) : Continuous (f t) := (hC t ht).reg.continuous
  have : IsFiniteMeasure μ := hfin
  set Ψ : ℝ → Phase d → Phase d := fun u z => Φ (projIcc 0 T hT u) z with hΨ
  have hΨc : ∀ z, Continuous fun u => Ψ u z := fun z =>
    (show ContinuousOn (fun u => Φ u z) (Icc 0 T) from fun u hu =>
      (h.deriv z 0 h0 u hu).continuousWithinAt).comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) (fun u => (projIcc 0 T hT u).2)
  have hΨm : ∀ u, Measurable (Ψ u) := fun u =>
    (h.cont 0 h0 _ (projIcc 0 T hT u).2).measurable
  set G : ℝ → Pos d := fun u => ∫ z, K (x - (Ψ u z).1) ∂μ with hG
  have hGF : ∀ u ∈ Icc (0 : ℝ) T, vlasovForce K (f u) x = G u := by
    intro u hu
    have hm0 : Measurable fun z => ENNReal.ofReal (f u z) :=
      (cont u hu).measurable.ennreal_ofReal
    simp only [hG,hΨ,projIcc_of_mem hT hu]
    have e := integral_map (μ:=μ) (h.cont 0 h0 u hu).measurable.aemeasurable
      (show AEStronglyMeasurable (fun z : Phase d => K (x-z.1)) (μ.map (Φ u)) from
        (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
    rw [← e, hpt u hu, integral_withDensity_eq_integral_toReal_smul hm0
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),vlasovForce]
    congr 1;funext z
    rw [ENNReal.toReal_ofReal ((hC u hu).nn z)]
  -- uniform `L^q` bound
  have hmeasI : Measurable fun p : Phase d => ‖K (x - p.1)‖ₑ ^ q :=
    ((hKm.comp (measurable_const.sub measurable_fst)).enorm).pow_const q
  set M : ℝ≥0∞ := ENNReal.ofReal C * Bq with hM
  have hMtop : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBq
  have hLqt : ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, ‖K (x - (Φ t z).1)‖ₑ ^ q ∂μ ≤ M := by
    intro t ht
    have e1 : ∫⁻ z, ‖K (x - (Φ t z).1)‖ₑ ^ q ∂μ =
        ∫⁻ p, ENNReal.ofReal (f t p) * ‖K (x - p.1)‖ₑ ^ q := by
      rw [← lintegral_map hmeasI (h.cont 0 h0 t ht).measurable, hpt t ht]
      exact lintegral_withDensity_eq_lintegral_mul _
        (cont t ht).measurable.ennreal_ofReal hmeasI
    have e2 : ∀ p : Phase d, ENNReal.ofReal (f t p) * ‖K (x - p.1)‖ₑ ^ q ≤
        ENNReal.ofReal C * (‖K (x - p.1)‖ₑ ^ q * ENNReal.ofReal (w (p.1 - (S+t) • p.2, p.2))) := by
      intro p
      have h1 : ENNReal.ofReal (f t p) ≤
          ENNReal.ofReal C * ENNReal.ofReal (w (p.1 - (S+t) • p.2, p.2)) := by
        rw [← ENNReal.ofReal_mul hC0]
        exact ENNReal.ofReal_le_ofReal ((hC t ht).size p)
      calc ENNReal.ofReal (f t p) * ‖K (x - p.1)‖ₑ ^ q
          ≤ ENNReal.ofReal C * ENNReal.ofReal (w (p.1 - (S+t) • p.2, p.2)) *
              ‖K (x - p.1)‖ₑ ^ q := mul_le_mul' h1 le_rfl
        _ = ENNReal.ofReal C * (‖K (x - p.1)‖ₑ ^ q * ENNReal.ofReal (w (p.1 - (S+t) • p.2, p.2))) := by
          rw [mul_assoc, mul_comm (ENNReal.ofReal (w (p.1 - (S+t) • p.2, p.2)))]
    rw [e1]
    refine (lintegral_mono e2).trans ?_
    rw [lintegral_const_mul' (ENNReal.ofReal C)
      (fun p : Phase d => ‖K (x - p.1)‖ₑ ^ q * ENNReal.ofReal (w (p.1 - (S+t) • p.2, p.2)))
      ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hbdq (S+t) x)
  have hLq : ∀ u, ∫⁻ z, ‖K (x - (Ψ u z).1)‖ₑ ^ q ∂μ ≤ M := fun u =>
    hLqt _ (projIcc 0 T hT u).2
  have hgm : ∀ u, AEStronglyMeasurable (fun z => K (x - (Ψ u z).1)) μ := fun u =>
    (hKm.comp (measurable_const.sub (measurable_fst.comp (hΨm u)))).aestronglyMeasurable
  have hgint : ∀ u, Integrable (fun z => K (x - (Ψ u z).1)) μ := by
    intro u
    refine ⟨hgm u, ?_⟩
    have hle : ∫⁻ z, ‖K (x - (Ψ u z).1)‖ₑ ∂μ ≤ ∫⁻ z, (1 + ‖K (x - (Ψ u z).1)‖ₑ ^ q) ∂μ :=
      lintegral_mono fun z => enorm_le_one_add_rpow hq1.le
    rw [lintegral_add_left measurable_const, lintegral_one] at hle
    exact hle.trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
      (hLq u).trans_lt hMtop.lt_top⟩)
  -- the exceptional set is null
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hnull : ∀ t ∈ Icc (0 : ℝ) T, μ {z | (Φ t z).1 = x} = 0 := by
    intro t ht
    have hA : MeasurableSet {p : Phase d | p.1 = x} :=
      measurable_fst (measurableSet_singleton x)
    rw [show {z | (Φ t z).1 = x} = Φ t ⁻¹' {p : Phase d | p.1 = x} from rfl,
      ← Measure.map_apply (h.cont 0 h0 t ht).measurable hA, hpt t ht]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [show {p : Phase d | p.1 = x} = ({x} : Set (Pos d)) ×ˢ (univ : Set (Pos d)) by
      ext p; simp, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  -- continuity of `G` by Vitali
  have hGc : Continuous G := by
    rw [continuous_iff_seqContinuous]
    intro useq u0 hu
    have hae : ∀ᵐ z ∂μ, Tendsto (fun n => K (x - (Ψ (useq n) z).1)) atTop
        (𝓝 (K (x - (Ψ u0 z).1))) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (hnull _ (projIcc 0 T hT u0).2)] with z hz
      have hne : x - (Ψ u0 z).1 ≠ 0 := by
        intro h0'; exact hz (sub_eq_zero.1 h0').symm
      have hKc : ContinuousAt K (x - (Ψ u0 z).1) :=
        hK2.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hne)
      have htend : Tendsto (fun n => x - (Ψ (useq n) z).1) atTop (𝓝 (x - (Ψ u0 z).1)) :=
        tendsto_const_nhds.sub ((continuous_fst.tendsto _).comp (((hΨc z).tendsto u0).comp hu))
      exact hKc.tendsto.comp htend
    have hui := unifIntegrable_of_lintegral_rpow_le hq1 (fun n => hgm (useq n)) hMtop
      (fun n => hLq (useq n))
    have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => hgm (useq n)) (memLp_one_iff_integrable.2 (hgint u0)) hui hae
    exact tendsto_integral_of_L1' _ (Filter.Eventually.of_forall fun n => hgint _) hL1
  exact hGc.continuousOn.congr fun u hu => hGF u hu

end KineticRiesz.Impl.LaneA.WeakEnvelope
