module
public import KineticRiesz.Ext.KRTag.RawLinear
/-! Measurability in parameters follows from the pointwise Picard limit.
The variable-endpoint integral argument uses the method of
LaneE.LinBackwardExists.measurable_intervalIntegral_param. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Impl.Holtsmark
variable {d : ℕ} {T : ℝ≥0} {L : ℝ} {Ω : Type*} [MeasurableSpace Ω]
local notation "I" => Icc (0:ℝ) T

lemma measurable_param_primitive {F : Ω → ℝ → Phase d} (hf : Measurable (Function.uncurry F)) :
    Measurable fun p : Ω × ℝ => ∫ s in (0:ℝ)..p.2, F p.1 s := by
  let G (q : (Ω × ℝ) × ℝ) := F q.1.1 q.2
  have hg : Measurable G := hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h₁ : Measurable fun p : Ω × ℝ => ∫ s in Ioc 0 p.2, F p.1 s := by
    have hs : MeasurableSet {q : (Ω × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.2} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    have h := (hg.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert h.measurable using 1
    funext p
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  have h₂ : Measurable fun p : Ω × ℝ => ∫ s in Ioc p.2 0, F p.1 s := by
    have hs : MeasurableSet {q : (Ω × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ 0} :=
      (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have h := (hg.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert h.measurable using 1
    funext p
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact h₁.sub h₂

variable {A : Ω → ℝ → Pos d →L[ℝ] Pos d} {U : Ω → C(Icc (0:ℝ) T,Pos d)}

theorem meas_picard (hA : Measurable (Function.uncurry A)) (hU : Measurable U)
    (n : ℕ) : Measurable fun p : Ω × ℝ =>
    picardIter (tagField (A p.1)) (tagInput (U p.1)) n p.2 := by
  have hcl : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have hm : Measurable fun p : Ω × ℝ => tagInput (U p.1) p.2 := by
    have hv : Continuous fun p : C(I,Pos d) × ℝ => p.1 (clampT T p.2) :=
      continuous_fst.eval (hcl.comp continuous_snd)
    exact (hv.measurable.comp ((hU.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_const
  induction n with
  | zero => exact hm
  | succ n ih =>
    simp only [picardIter_succ]
    refine hm.add (measurable_param_primitive (F := fun ω s =>
      tagField (A ω) s (picardIter (tagField (A ω)) (tagInput (U ω)) n s)) ?_)
    exact ih.snd.prodMk (measurable_clm_apply_gen hA ih.fst)

theorem measurable_raw (hA : Measurable (Function.uncurry A)) (hU : Measurable U)
    (hm : ∀ ω, Measurable (A ω)) (hb : ∀ ω s, ‖A ω s‖ ≤ L) :
    Measurable fun ω => rawPath (hm ω) (hb ω) (U ω) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hx (n : ℕ) : Measurable fun ω =>
      picardIter (tagField (A ω)) (tagInput (U ω)) n t :=
    (meas_picard hA hU n).comp (measurable_id.prodMk (measurable_const (a := (t:ℝ))))
  refine measurable_of_tendsto_metrizable hx (tendsto_pi_nhds.mpr ?_)
  intro ω
  exact (raw_exists (hm ω) (hb ω) (U ω)).choose_spec.1 t t.2

#print axioms measurable_raw
end KineticRiesz.Pro.Tagged
