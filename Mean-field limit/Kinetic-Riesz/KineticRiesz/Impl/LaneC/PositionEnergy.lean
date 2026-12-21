module

public import KineticRiesz.Impl.LaneC.SplitSupport

/-! Replace the position map by its bounded version only off a null set.
The singular potential is restored away from the diagonal separately in
the double integral, in each marginal and in the unordered finite sum. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Radial
open MeasureTheory Set Filter
open KineticRiesz.Impl.LaneC.Elimination
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : ℕ} {ρ : Measure (Space d)} [IsProbabilityMeasure ρ] {s δ D r : ℝ}
  {posMap posMap₀ : X → Space d}

theorem val_meas (s : ℝ) : Measurable (val s) := by
  unfold val
  by_cases hs : s = 0 <;> simp only [hs,ite_true,ite_false] <;> fun_prop

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem no_charged_fiber (hm : Measurable posMap) (hposMap : μ.map posMap = ρ)
    (hzero : ∀ x, ρ {x} = 0) (x : X) : ∀ᵐ y ∂μ, posMap x ≠ posMap y := by
  have h : ∀ᵐ z ∂μ.map posMap, posMap x ≠ z := by
    rw [hposMap,ae_iff]
    have he : {z | ¬ posMap x ≠ z} = {posMap x} := by ext z; simp [eq_comm]
    rw [he]
    exact hzero _
  exact ae_of_ae_map hm.aemeasurable h

omit [MeasurableSpace X] in
theorem split_off_diag {x y : X} (hxy : posMap x ≠ posMap y) :
    val s ‖posMap x - posMap y‖ = lo s δ posMap x y + hi s δ posMap x y := by
  change val s ‖posMap x - posMap y‖ = reg s δ ‖posMap x - posMap y‖ + gap s δ ‖posMap x - posMap y‖
  rw [gap,ite_eq_right (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
  ring

theorem split_energy (hm : Measurable posMap) (hposMap : μ.map posMap = ρ)
    (he : posMap =ᵐ[μ] posMap₀) (hzero : ∀ x, ρ {x} = 0)
    {p : Space d → ℝ} {I : ℝ} (hp : ∀ x, p x = ∫ y, val s ‖x-y‖ ∂ρ)
    (hI : I = ∫ x, p x ∂ρ) (hL : Rows μ (lo s δ posMap) D)
    (hT : Rows μ (hi s δ posMap) r) (N : ℕ) :
    ∀ᵐ z ∂iid μ N, raw (fun x y => val s ‖posMap₀ x - posMap₀ y‖) (p ∘ posMap₀) I z =
      splitRaw μ (lo s δ posMap) (hi s δ posMap) z := by
  have hne := no_charged_fiber hm hposMap hzero
  have hmeas : Measurable (fun w : Space d × Space d => val s ‖w.1 - w.2‖) :=
    (val_meas s).comp (measurable_fst.sub measurable_snd).norm
  have hpm : Measurable p := by
    rw [funext hp]
    exact (hmeas.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hpot (x : X) : p (posMap x) = pot μ (lo s δ posMap) x + pot μ (hi s δ posMap) x := by
    have hmx : Measurable (fun y => val s ‖posMap x - y‖) :=
      (val_meas s).comp ((measurable_const (a := posMap x)).sub measurable_id).norm
    rw [hp,← hposMap,integral_map hm.aemeasurable hmx.aestronglyMeasurable]
    unfold pot
    rw [← integral_add (hL.int x) (hT.int x)]
    exact integral_congr_ae ((hne x).mono fun _ h => split_off_diag h)
  have hint : I = avg μ (lo s δ posMap) + avg μ (hi s δ posMap) := by
    rw [hI,← hposMap,integral_map hm.aemeasurable hpm.aestronglyMeasurable]
    unfold avg
    rw [← integral_add hL.potInt hT.potInt]
    exact integral_congr_ae (ae_of_all _ hpot)
  have hpair : ∀ᵐ w ∂μ.prod μ, posMap w.1 ≠ posMap w.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm.comp measurable_fst)
      (hm.comp measurable_snd)).compl).mpr (ae_of_all _ hne)
  have hdiag : ∀ᵐ z ∂iid μ N, ∀ i j : Fin N, i < j → posMap (z i) ≠ posMap (z j) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((iid_pair μ hij.ne).quasiMeasurePreserving.ae hpair).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hij h).elim
  have horig : ∀ᵐ z ∂iid μ N, ∀ i, posMap (z i) = posMap₀ (z i) :=
    ae_all_iff.mpr fun i => (eval_iid μ i).quasiMeasurePreserving.ae he
  filter_upwards [hdiag,horig] with z hz hz'
  have hpair' : pairs (fun x y => val s ‖posMap₀ x - posMap₀ y‖) z =
      pairs (fun x y => lo s δ posMap x y + hi s δ posMap x y) z := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij,ite_eq_left hij]
      dsimp only
      rw [← hz' i,← hz' j]
      exact split_off_diag (hz i j hij)
    · rw [ite_eq_right hij,ite_eq_right hij]
  unfold splitRaw raw
  simp only [Function.comp_apply,← hz',hpot,hpair',hint]

theorem position_control (hm₀ : Measurable posMap₀) (hposMap₀ : μ.map posMap₀ = ρ)
    (hzero : ∀ x, ρ {x} = 0) {M : ℝ≥0∞} (hρ : ρ ≤ M • volume) (hM : M ≠ ∞)
    (hs : 0 ≤ s) (hsd : s < (d : ℝ) / 2)
    (hlog : s = 0 → ∃ R : ℝ, ∀ᵐ x ∂ρ, ‖x‖ ≤ R)
    {p : Space d → ℝ} {I : ℝ} (hp : ∀ x, p x = ∫ y, val s ‖x-y‖ ∂ρ)
    (hI : I = ∫ x, p x ∂ρ) (β : ℕ → ℝ) {B : ℝ} (hb : ∀ N, 0 ≤ β N ∧ β N ≤ B) :
    ∃ C K : ℝ, ∀ N, Tilt.Control (iid μ N) (fun z =>
      -β N * raw (fun x y => val s ‖posMap₀ x - posMap₀ y‖) (p ∘ posMap₀) I z) C K := by
  obtain ⟨posMap,hm,hposMap,he,hl⟩ := position_version hm₀ hposMap₀ hlog
  have hB := (hb 0).1.trans (hb 0).2
  obtain ⟨δ,D,hδ,hL,hd,hT,hT0⟩ := split_rows hm hposMap hρ hM hs hsd hl (rowCut_pos hB)
  refine partition_split hL (low_test posMap hδ hs) hd hT hT0 β hb (fun N => ?_)
  filter_upwards [split_energy hm hposMap he hzero hp hI hL hT N] with z hz
  exact congrArg (fun u : ℝ => -β N * u) hz

end KineticRiesz.Impl.LaneC.Radial
