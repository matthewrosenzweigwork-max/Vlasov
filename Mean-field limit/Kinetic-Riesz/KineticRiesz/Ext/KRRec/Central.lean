module
public import KineticRiesz.Ext.KRRec.Incoming
public import KineticRiesz.Impl.LaneG.FailEntZeroUpper
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open ProbabilityTheory
variable {D : FailData d} {j K : ℕ} {Z : (Fin n → Unshifted d) → Config d (2*n)}
   {A : Set (Fin n → Param d)} {X : (Fin n → Param d) → Config d (2*n)} {B : ℝ}

lemma central (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d) (hlam : 0 < lam)
    (hD : IsFailData d s D) (sys : System s lam ℓ h c S n K)
    (hB : 0 ≤ B) (hz : ∀ U, MeasurableSet U → bases D j n (Z ⁻¹' U) ≤ ENNReal.ofReal B * volume U)
    (hA : MeasurableSet A) (hA' : ENNReal.ofReal (Real.exp (-((2*n:ℕ):ℝ))) ≤ iid D j n A)
    (hm : Measurable X) (hx : ∀ᵐ w ∂iid D j n, w ∈ A → Good s lam ℓ h c S Z X w) :
    ∀ U, MeasurableSet U → ((iid D j n)[|A]).map X U ≤
      ENNReal.ofReal (Real.exp ((2*n:ℕ):ℝ) * (cost d (2*n) K ℓ * B)) * volume U := by
  obtain ⟨Φ, hsolm, hΦ, he, hvol⟩ :=
    failure_I2_iface d (2*n) s lam h (Or.inl ⟨hs,hsd⟩) hlam sys.hh.le
  have ht : -h ∈ Icc (-h) h := left_mem_Icc.mpr (neg_le_self sys.hh.le)
  have hin := incoming hd hD sys hB hz hA hA' hm hx (hΦ (-h)) (fun W z hz => he W z hz _ ht)
  let T := solSet d (2*n) s lam h
  have hT : MeasurableSet T := hsolm
  let μ := ((iid D j n)[|A]).map X
  have hμT : μ Tᶜ = 0 := by
    unfold μ
    rw [Measure.map_apply hm hT.compl,ProbabilityTheory.cond,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply (hm hT.compl)]
    suffices hh : iid D j n (X ⁻¹' Tᶜ ∩ A) = 0 by rw [hh,mul_zero]
    refine measure_mono_null ?_ (ae_iff.mp hx)
    intro w hw hg
    obtain ⟨x,hx,-⟩ := hg hw.2
    exact hw.1 (show X w ∈ T from ⟨x,hx⟩)
  intro U hU
  obtain ⟨hmV,hV⟩ := (hvol _ ht).2 (U ∩ T) inter_subset_right (hU.inter hT)
  let V := Φ (-h) '' (U ∩ T)
  have hb := hin V
  rw [← Measure.map_map (hΦ _) hm,Measure.map_apply (hΦ _) hmV,Measure.smul_apply,
    smul_eq_mul] at hb
  rw [← measure_inter_conull hμT]
  exact (measure_mono (subset_preimage_image (Φ (-h)) (U ∩ T))).trans
    (hb.trans (mul_le_mul_of_nonneg_left (hV.le.trans (measure_mono inter_subset_left)) bot_le))

@[expose] def endpoints (s lam h : ℝ) (μ : Measure (Config d N)) :=
  mixLaw (μ.map (exactFlowAt (odeField s lam) (-h) h (-h)))
    (μ.map (phaseMap (srcS d) ∘ exactFlowAt (odeField s lam) (-h) h h))

lemma endpoints_le (hs : 0 < s) (hsd : s < d) (hlam : 0 < lam) (hh : 0 ≤ h)
    {μ : Measure (Config d N)} [IsProbabilityMeasure μ]
    (hK : ∀ U, MeasurableSet U → μ U ≤ ENNReal.ofReal B * volume U) :
    IsProbabilityMeasure (endpoints s lam h μ) ∧
      ∀ U, MeasurableSet U → endpoints s lam h μ U ≤ ENNReal.ofReal (2 * B) * volume U := by
  have hrs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,hsd⟩
  have htm : -h ∈ Icc (-h) h := left_mem_Icc.mpr (neg_le_self hh)
  have htp : h ∈ Icc (-h) h := right_mem_Icc.mpr (neg_le_self hh)
  have hK' : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal B * volume (A ∩ univ) := fun A hA => by
    rw [inter_univ]; exact hK A hA
  have hμS : μ (univ : Set (Config d N))ᶜ = 0 := by simp
  obtain ⟨-, -, hTmc, hTmb⟩ := map_exactFlowAt_le_endSet hrs hlam hh htm MeasurableSet.univ hK' hμS
  obtain ⟨hTp', -, hTpc', hTpb'⟩ := map_exactFlowAt_le_endSet hrs hlam hh htp MeasurableSet.univ hK' hμS
  obtain ⟨-, -, hTpc, hTpb⟩ := map_phaseMap_le (srcS d) hTp' hTpb' hTpc'
  have hmix := mixLaw_le_of_le hTmb hTpb hTmc hTpc
  have hEm := measurable_exactFlowAt (N := N) hrs hlam hh htm
  have hEp := measurable_exactFlowAt (N := N) hrs hlam hh htp
  rw [endpoints, ← Measure.map_map (measurable_phaseMap' _) hEp]
  refine ⟨?_, fun A hA => (hmix.2 A hA).trans (by gcongr; exact inter_subset_left)⟩
  have : IsProbabilityMeasure (μ.map (exactFlowAt (odeField s lam) (-h) h (-h))) :=
    (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((μ.map (exactFlowAt (odeField s lam) (-h) h h)).map
      (phaseMap (srcS d))) := by
    have : IsProbabilityMeasure (μ.map (exactFlowAt (odeField s lam) (-h) h h)) :=
      (Measure.isProbabilityMeasure_map_iff hEp.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_phaseMap' _).aemeasurable).2 inferInstance
  constructor
  rw [mixLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

end KineticRiesz.Pro.Round.Recovery
