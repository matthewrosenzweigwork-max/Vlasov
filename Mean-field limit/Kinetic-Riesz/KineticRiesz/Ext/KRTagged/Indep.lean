module
public import KineticRiesz.Ext.KRTagged.Blocks
public import KineticRiesz.Ext.KRTagged.Open
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A joint weak limit of the first k labels and a symmetric statistic
under a product law has independent components. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Impl.LaneE.Criterion

private theorem liminf_prod_le {A B D : ℕ → ℝ≥0∞} {b c : ℝ≥0∞}
    {l : Filter ℕ} [l.NeBot] (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h : ∀ᶠ n in l, A n ≤ c * B n + D n)
    (hB : limsup B l ≤ b) (hD : Tendsto D l (𝓝 0)) : liminf A l ≤ c * b := by
  have hi : Tendsto (fun x : ℝ≥0∞ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun x : ℝ≥0∞ => c * (b+x) + x) (𝓝[>] 0) (𝓝 (c*b)) := by
    simpa using (ENNReal.Tendsto.const_mul (a := c)
      (tendsto_const_nhds (x := b) |>.add hi) (Or.inr hc)).add hi
  apply ge_of_tendsto hh
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hbx : b < b + x := by
    refine lt_of_le_of_ne (le_add_right le_rfl) ?_
    intro he
    have hxfin : x ≠ ⊤ := ne_top_of_le_ne_top hb ((le_add_left le_rfl).trans_eq he.symm)
    have he' := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add hb hxfin] at he'
    linarith [ENNReal.toReal_pos hx'.ne' hxfin]
  refine le_trans liminf_le_limsup (limsup_le_of_le (h := ?_))
  filter_upwards [h,eventually_lt_of_limsup_lt (hB.trans_lt hbx),hD.eventually_lt_const hx']
    with n hn hbn hdn
  exact hn.trans (add_le_add (mul_le_mul_right hbn.le _) hdn.le)

variable {d k : ℕ} {f₀ : Phase d → ℝ}
  {X Ω : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem indep_of_symmetric
    (hf : IsProbDensity f₀)
    {Y : ∀ n, Config d (k+n) → X} {Z : Ω → Config d k} {W : Ω → X}
    (hm : ∀ n, Measurable (Y n))
    (hs : ∀ n x (σ : Equiv.Perm (Fin (k+n))), Y n (x ∘ σ) = Y n x)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (h : letI := fun n => LaneE.prodLaw_isProbabilityMeasure hf (k+n)
      TendstoInDistribution (fun n x => ((fun i => x (Fin.castAdd n i)), Y n x)) l
        (fun ω => (Z ω,W ω)) (fun n => prodLaw f₀ (k+n)) P) :
    IndepFun W Z P := by
  classical
  by_cases hk : k = 0
  · subst k
    have he : Z = fun _ => 0 := funext fun ω => Subsingleton.elim _ _
    rw [he]
    exact indepFun_const_right W _
  haveI := fun n => LaneE.prodLaw_isProbabilityMeasure hf (k+n)
  haveI := LaneE.prodLaw_isProbabilityMeasure hf k
  have hW := h.continuous_comp continuous_snd
  have hwm : AEMeasurable W P := hW.aemeasurable_limit
  let α := P.map fun ω => (Z ω,W ω)
  let β := P.map W
  have hα : IsProbabilityMeasure α := by have := h.aemeasurable_limit; unfold α; infer_instance
  have hβ : IsProbabilityMeasure β := by unfold β; infer_instance
  have hblocks : Tendsto (fun n => (((k+n)/k : ℕ):ℝ)) l atTop := by
    have h1 := tendsto_div_blocks (k := fun _ => k) (fun _ => by omega)
      (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
    have h2 : Tendsto (fun n => k+n) l atTop := by
      refine (tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id).mono_left hl
    exact h1.comp h2
  have hD : Tendsto (fun n => ENNReal.ofReal (Real.sqrt ((((k+n)/k : ℕ):ℝ)⁻¹))) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero.comp hblocks).sqrt)

  have hrect : ∀ S B, IsOpen S → IsOpen B → α (S ×ˢ B) ≤ prodLaw f₀ k S * β (closure B) := by
    intro S B hS hB
    have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto (hS.prod hB)
    have hv := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hW.tendsto
      (isClosed_closure (s := B))
    refine hu.trans (liminf_prod_le (measure_ne_top β _) (measure_ne_top _ _) ?_ hv hD)
    filter_upwards [hblocks.eventually_gt_atTop 0] with n hn
    change (prodLaw f₀ (k+n)).map (fun x => ((fun i => x (Fin.castAdd n i)),Y n x)) (S ×ˢ B) ≤
      prodLaw f₀ k S * ((prodLaw f₀ (k+n)).map (Y n)) (closure B) + _
    rw [Measure.map_apply (by have := hm n; fun_prop) (hS.prod hB).measurableSet,
      Measure.map_apply (hm n) isClosed_closure.measurableSet]
    have hE (σ : Equiv.Perm (Fin (k+n))) : (fun x => x ∘ σ) ⁻¹' (Y n ⁻¹' B) = Y n ⁻¹' B := by
      ext x
      simp only [mem_preimage, hs]
    have hN : 0 < (k+n)/k := by exact_mod_cast hn
    have he := event_bound hf (Nat.le_add_right k n) hN hS.measurableSet
      (hm n hB.measurableSet) hE
    exact he.trans (add_le_add (mul_le_mul_right
      (measure_mono (preimage_mono subset_closure)) _) le_rfl)
  have he := rectangles_of_open hrect
  refine IndepFun.symm (indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_)
  intro S B hS hB
  have h1 := he S univ hS MeasurableSet.univ
  have h2 := he S B hS hB
  have hpair : AEMeasurable (fun ω => (Z ω,W ω)) P := h.aemeasurable_limit
  unfold α at h1 h2
  rw [Measure.map_apply_of_aemeasurable hpair (hS.prod MeasurableSet.univ), measure_univ, mul_one] at h1
  have hlabel : P (Z ⁻¹' S) = prodLaw f₀ k S := by simpa [prod_univ] using! h1
  rw [Measure.map_apply_of_aemeasurable hpair (hS.prod hB)] at h2
  rw [hlabel,← Measure.map_apply_of_aemeasurable hwm hB]
  exact h2

#print axioms indep_of_symmetric
end KineticRiesz.Pro.Tagged
