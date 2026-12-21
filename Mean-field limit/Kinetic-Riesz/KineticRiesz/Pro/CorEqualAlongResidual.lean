module
public import KineticRiesz.Pro.CorEqualAlongTracking
public import KineticRiesz.Pro.ThMainRestTail
public import KineticRiesz.Pro.ThMainEnergy
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}

theorem small_modEnergy_along (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (ht : Tendsto b atTop (𝓝 0)) (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • r n ≤ densMeas f) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      ∫⁻ Z, ENNReal.ofReal (modEnergy s Z) ∂(Measure.pi fun _ : Fin (I n) => r n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hρ⟩ := rho_bound hf
  have hkin : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) ≠ ⊤ := by
    rw [restore_kinetic_eq hf.1, kineticPart, ← ofReal_integral_eq_lintegral_ofReal hf.2.1
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (hf.1.1 z))]
    exact ENNReal.ofReal_ne_top
  let W : Pos d → ℝ := fun x => max 0 (rieszPotential s x)
  have hm : Measurable W := measurable_const.max (restore_measurable_rieszPotential s)
  have hi : ∫⁻ u in Metric.ball (0 : Pos d) 1, ENNReal.ofReal (W u) ≠ ⊤ := by
    simpa only [W, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
      using restore_rieszPotential_ball hd hs0 hs
  have hfar : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ y : Pos d, R ≤ ‖y‖ → W y ≤ C := by
    intro R hR
    obtain ⟨C,hC⟩ := restore_rieszPotential_far (d := d) hs0 hR
    exact ⟨max 0 C, fun y hy => max_le_max le_rfl (hC y hy)⟩
  have hG : ∀ z w : Phase d, ENNReal.ofReal (-W (z.1 - w.1)) ≤ 0 + 0 := by
    intro z w
    rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (le_max_left _ _))]
    exact zero_le
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨c,hc,h⟩ := restore_energy_small (by omega : 1 ≤ d) hf.1 hM hρ hkin hm hi hfar
    (G := fun _ => 0) measurable_const (by simp) hG 0 hε
  filter_upwards [ht.eventually_lt_const hc] with n hn
  apply le_trans _ (h (b n) (hb n) hn (I n) (r n) (by infer_instance) (hr n))
  refine mul_le_mul_right (lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_) _
  rw [sub_zero]
  exact le_abs_self _

theorem small_track_along (hI : Tendsto I atTop atTop) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • r n ≤ densMeas f) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      track s T Φ (Measure.pi fun _ : Fin (I n) => r n)) atTop (𝓝 0) := by
  obtain ⟨A,C,hA,hh⟩ := track_bound hd hs0 hs hf.1 hT hΦ
  have hm := small_modEnergy_along (I := I) hd hs0 hs hf hb ht r hr
  have he := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) hm (Or.inr ENNReal.ofReal_ne_top)
  have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (ENNReal.tendsto_ofReal ht)
    (Or.inr ENNReal.ofReal_ne_top)
  have hsum := he.add hc
  simp only [ENNReal.ofReal_zero, mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hI.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  rw [mul_left_comm (ENNReal.ofReal A), mul_comm (ENNReal.ofReal C), ← mul_add]
  refine mul_le_mul_right ?_ _
  let P := Measure.pi fun _ : Fin (I n) => r n
  have hμ : (∫⁻ _Z, ENNReal.ofReal C ∂P) = ENNReal.ofReal C := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hμ,
    ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [restoring_noCollision hd hf.1 (hb n) (r n) (hr n) (I n)] with Z hZ
  refine iSup_le fun t => (ENNReal.ofReal_le_ofReal (hh (I n) hn Z hZ t)).trans ?_
  exact ENNReal.ofReal_add_le.trans (by rw [ENNReal.ofReal_mul hA])

theorem residual_tail_along (hI : Tendsto I atTop atTop) (hd : 2 ≤ d) (hs0 : 0 < s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (ht : Tendsto b atTop (𝓝 0)) (w : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (w n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas f) (r : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      ∫⁻ Z, tailCost s r Z ∂(Measure.pi fun _ : Fin (I n) => w n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a:=2) (small_modEnergy_along (I := I) hd hs0.le hs hf hb ht w hr)
    (Or.inr (by norm_num))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hI.eventually (eventually_gt_atTop 0)] with n hn
  rw [mul_left_comm 2, ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  exact mul_le_mul_right (lintegral_mono (tail_mod hs0 hn r)) _

theorem small_error_along (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (he : VlasovEnergyFinite s f)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • r n ≤ densMeas f) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      error s (vlasovEnergy s f) (Measure.pi fun _ : Fin (I n) => r n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hρ⟩ := rho_bound hf
  have hkin : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) ≠ ⊤ := by
    rw [restore_kinetic_eq hf.1]; exact he.1.ne

  obtain ⟨G,hGm,hGi,hG⟩ : ∃ G : Phase d → ℝ≥0∞, Measurable G ∧
      ∫⁻ z, G z ∂(densMeas f) ≠ ⊤ ∧
      ∀ z w : Phase d, ENNReal.ofReal (-rieszPotential s (z.1 - w.1)) ≤ G z + G w := by
    by_cases hs' : s = 0
    · subst hs'
      exact ⟨fun z => ENNReal.ofReal (Real.log (1 + ‖z.1‖)),
        ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
          (measurable_const.add measurable_fst.norm)),
        restore_log_moment hf.1 he.2.2, restore_rieszPotential_neg_zero⟩
    · exact ⟨fun _ => 0, measurable_const, by simp,
        restore_rieszPotential_neg_pos (lt_of_le_of_ne hs0 (Ne.symm hs'))⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨c,hc,h⟩ := restore_energy_small (by omega : 1 ≤ d) hf.1 hM hρ hkin
    (restore_measurable_rieszPotential s) (restore_rieszPotential_ball hd hs0 hs)
    (fun _ hR => restore_rieszPotential_far hs0 hR) hGm hGi hG (vlasovEnergy s f) hε
  filter_upwards [ht.eventually_lt_const hc] with n hn
  exact h (b n) (hb n) hn (I n) (r n) (by infer_instance) (hr n)

theorem energy_blend_along (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (he : VlasovEnergyFinite s f)
    {a : ℕ → ℝ} (ha1 : ∀ n, a n < 1) (ht : Tendsto a atTop (𝓝 1))
    {Q : (N : ℕ) → Config d (I N) → ℝ} {P : (N : ℕ) → Measure (Config d (I N))}
    [∀ n, IsProbabilityMeasure (P n)]
    (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (1-a n) • r n ≤ densMeas f)
    (hQ : ∀ n, configMeas (Q n) = blend (a n) (P n) (Measure.pi fun _ => r n))
    (E : ℕ → ℝ) (hE : Tendsto E atTop (𝓝 (vlasovEnergy s f)))
    (hP : Tendsto (fun n => error s (E n) (P n)) atTop (𝓝 0)) :
    EnergyAlong I s f (fun n => configMeas (Q n)) := by
  have hb : Tendsto (fun n => 1 - a n) atTop (𝓝 0) := by simpa using ht.const_sub 1
  have hsmall := small_error_along (I := I) hd hs0 hs hf he (fun n => sub_pos.2 (ha1 n)) hb r hr

  have hlim := (hP.add (ENNReal.tendsto_ofReal ((hE.sub_const (vlasovEnergy s f)).abs))).add hsmall
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero, zero_add] at hlim
  refine ⟨he, fun n => Impl.LaneG.Failure.densLaw_collision (by omega : 1 ≤ d) (Q n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_⟩
  simp only [hQ, blend, lintegral_add_measure, lintegral_smul_measure]
  exact add_le_add_left ((mul_le_of_le_one_left zero_le (by simpa using (ha1 n).le)).trans
    (error_const (P := P n) s (E n) (vlasovEnergy s f))) _


end KineticRiesz.Pro.EqualGrid
