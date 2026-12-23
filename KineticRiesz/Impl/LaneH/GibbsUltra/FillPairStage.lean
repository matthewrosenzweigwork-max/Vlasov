module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillTail
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillInitial
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH InformationTheory
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α]

/-- For a fixed admissible target, choose truncation level first, then the
stage's block KL tolerance, then the population. The unbounded potential is
controlled by the exact good/partner split, not by a full density bound
that could grow with population. -/
theorem twoStage_mean_upper (P : Measure α) [IsProbabilityMeasure P]
    (U G J : ℕ → ℕ → Measure α) {W : α → ℝ} (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z)
    (hWP : Integrable W P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hSplit : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (U j n) ∧
      U j n = G j n + J j n ∧ G j n ≤ C • P ∧ Integrable W (J j n))
    (hJ : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∫ z, W z ∂J j n ≤ η)
    (hKL : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ᶠ n in atTop, klDiv (U j n) P ≤ ENNReal.ofReal η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      Integrable W (U j n) ∧ (∫ z, W z ∂U j n) ≤ (∫ z, W z ∂P) + ε := by
  let a := ε / (8*(C.toReal+1))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨m,hm⟩ := ((tendsto_integral_abs_sub_truncAt hWP).eventually
    (eventually_lt_nhds ha)).exists
  let w : α → ℝ := fun z => truncAt (m:ℝ) (W z)
  have hwm : Measurable w := (measurable_truncAt _).comp hW
  have hwZ (x : α) : w x = min (W x) (m:ℝ) := by
    change max (-(m:ℝ)) (min (W x) (m:ℝ)) = _
    exact max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (le_min (hW0 x) (Nat.cast_nonneg _)))
  have hw0 (x : α) : 0 ≤ w x := by rw [hwZ]; exact le_min (hW0 _) (Nat.cast_nonneg _)
  have hww (x : α) : w x ≤ W x := by rw [hwZ]; exact min_le_left _ _
  have hwB (x : α) : |w x| ≤ (m:ℝ) := by rw [abs_of_nonneg (hw0 x),hwZ]; exact min_le_right _ _
  let θ := (ε / (4*((m:ℝ)+1)))^2 / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  filter_upwards [hSplit,hJ (ε/4) (by positivity),hKL θ hθ] with j hs ht hK
  filter_upwards [hs,ht,hK] with n hs ht hK
  obtain ⟨hU,hSum,hdom,hJi⟩ := hs
  have hGi : Integrable W (G j n) :=
    (hWP.smul_measure hC).mono_measure hdom
  have hUi : Integrable W (U j n) := hSum ▸ hGi.add_measure hJi
  have hwUi : Integrable w (U j n) := hUi.mono' hwm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hw0 z)]; exact hww z)
  have hwPi : Integrable w P := hWP.mono' hwm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hw0 z)]; exact hww z)
  have hwGi : Integrable w (G j n) := hGi.mono' hwm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hw0 z)]; exact hww z)
  have hwJi : Integrable w (J j n) := hJi.mono' hwm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hw0 z)]; exact hww z)
  have hE := abs_integral_sub_le_of_klDiv hwm hwB hθ.le hK
  have hθ' : Real.sqrt (2*θ) = ε/(4*((m:ℝ)+1)) := by
    dsimp only [θ]
    rw [show 2*((ε/(4*((m:ℝ)+1)))^2/2) = (ε/(4*((m:ℝ)+1)))^2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hθ'] at hE
  have htr : (∫ z, w z ∂U j n) ≤ (∫ z, W z ∂P) + ε/4 := by
    have htW := integral_mono hwPi hWP hww
    have he := (le_abs_self _).trans hE
    have hb : (m:ℝ)*(ε/(4*((m:ℝ)+1))) ≤ ε/4 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have htailP : (∫ x, W x-w x ∂P) < a := by
    apply lt_of_eq_of_lt _ hm
    apply integral_congr_ae
    exact ae_of_all _ fun x => (abs_of_nonneg (sub_nonneg.mpr (hww x))).symm
  have htailG := integral_mono_measure hdom (ae_of_all _ fun x => sub_nonneg.mpr (hww x))
    ((hWP.sub hwPi).smul_measure hC)
  rw [integral_smul_measure,smul_eq_mul] at htailG
  have htailB : C.toReal * (∫ x, W x-w x ∂P) ≤ ε/4 := by
    have hh := mul_le_mul_of_nonneg_left htailP.le (ENNReal.toReal_nonneg (a := C))
    have hc : C.toReal*a ≤ ε/4 := by
      dsimp only [a]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [ENNReal.toReal_nonneg (a := C)]
    exact hh.trans hc
  have htailJ : (∫ x, W x-w x ∂J j n) ≤ ε/4 :=
    (integral_mono (hJi.sub hwJi) hJi (fun x => sub_le_self _ (hw0 x))).trans ht
  have htailU : (∫ x, W x-w x ∂U j n) ≤ ε/2 := by
    change (∫ x, (W-w) x ∂U j n) ≤ ε/2
    rw [hSum,integral_add_measure (hGi.sub hwGi) (hJi.sub hwJi)]
    simp only [Pi.sub_apply]
    linarith [htailG.trans htailB,htailJ]
  refine ⟨hUi,?_⟩
  have hh := integral_sub hUi hwUi
  change (∫ x, W x - w x ∂U j n) = _ at hh
  change (∫ x, W x - w x ∂U j n) ≤ ε/2 at htailU
  rw [hh] at htailU
  linarith

end KineticRiesz.Impl.LaneH.GibbsUltra
