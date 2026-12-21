module

public import KineticRiesz.Pro.ThMainTime
public import KineticRiesz.Pro.ThMainTrackEnergy
public import KineticRiesz.Impl.LaneE.X5dStab

/-! Restoring law contribution to the tracking estimate in th:main.
Only the positive part of the potential is integrated against this law. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF KineticRiesz.LaneG MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneA.ThClassPathMeas

variable {d N q : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d}

theorem char_av (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsProbDensity f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ) :
    ∃ B : ℝ, ∀ z, ∀ t ∈ Icc (0:ℝ) T,
      ‖(Φ t z).1 - z.1‖^2 + ‖(Φ t z).2‖^2 ≤
        2 * (1 + T^2) * ‖z.2‖^2 + 2 * (1 + T^2) * B^2 := by
  obtain ⟨R,hR⟩ := hΦ.density_bound
  have hp := restore_densMeas_isProb hf
  have hm : densMeas f univ ≤ (↑(1:ℝ≥0) : ℝ≥0∞) := by simp
  have hB := Impl.LaneE.X5d.field_bound_sol (by omega : 1 ≤ d) hs0
    (by linarith : s + 1 < d) hΦ hm hR
  let B := Impl.LaneE.X5d.superB d s R 1
  have hB0 : 0 ≤ B := Impl.LaneE.X5d.superB_nonneg (by linarith : s + 1 < d) R 1
  refine ⟨B*T, fun z t ht => ?_⟩
  have hv : ‖(Φ t z).2‖ ≤ ‖z.2‖ + B*T :=
    Impl.IntFlow.vel_norm hΦ.field_integrable hΦ.flow_eq hB z ht
  have hx : ‖(Φ t z).1 - z.1‖ ≤ (‖z.2‖ + B*T) * T := by
    have hx := Impl.IntFlow.pos_sub hΦ.field_integrable hΦ.flow_eq hB z le_rfl ht.1 ht.2
    rw [Impl.IntFlow.flow_zero hΦ.field_integrable hΦ.flow_eq z hT.le, sub_zero] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ ‖z.2‖ + B*T by positivity))
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)).trans ?_
  nlinarith only [mul_nonneg (show 0 ≤ 1+T^2 by positivity) (sq_nonneg (‖z.2‖ - B*T))]

theorem track_sum (Y Z : Config d N) (ψ : Phase d → Phase d) {B : ℝ}
    (hB : ∀ z, ‖(ψ z).1 - z.1‖^2 + ‖(ψ z).2‖^2 ≤
        2 * (1 + T^2) * ‖z.2‖^2 + 2 * (1 + T^2) * B^2) :
    (∑ i, (‖(Y i).1 - (ψ (Z i)).1‖^2 + ‖(Y i).2 - (ψ (Z i)).2‖^2)) ≤
      2 * moveSum Z Y + 2 * speedSum Y + 4 * (1+T^2) * speedSum Z +
      (N:ℝ) * (4 * (1+T^2) * B^2) := by
  have aux (x y z : Pos d) : ‖x-y‖^2 ≤ 2*‖x-z‖^2 + 2*‖y-z‖^2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev z y] at h
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖x-z‖ - ‖y-z‖)]
  unfold moveSum speedSum
  have csum (c : ℝ) : (N:ℝ) * c = ∑ _i : Fin N, c := by simp
  rw [csum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hv := aux (Y i).2 (ψ (Z i)).2 0
  simp only [sub_zero] at hv
  linarith only [hB (Z i), aux (Y i).1 (ψ (Z i)).1 (Z i).1, hv]

theorem track_bound (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsProbDensity f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ) :
    ∃ A C : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 0 < N → ∀ (Z : Config d N), NoCollision Z →
      ∀ t : Icc (0 : ℝ) T, (N : ℝ)⁻¹ * ∑ i,
        (‖(particlePath (odeField s 1) T Z t i).1 - (Φ t (Z i)).1‖ ^ 2
        + ‖(particlePath (odeField s 1) T Z t i).2 - (Φ t (Z i)).2‖ ^ 2)
        ≤ A * modEnergy s Z + C := by
  obtain ⟨B,hB⟩ := char_av hd hs0 hs hf hT hΦ
  refine ⟨24*(1+T^2), (1+T^2)*(96*T^2+4*B^2), by positivity, fun N hN Z hZ t => ?_⟩
  have hc : (0:ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨w, hw0, hw⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d N)
    (contDiffOn_pairField_riesz (1 / (N : ℝ)) s) (x₀ := Z) hZ (fun U _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_unif hs0 hc (groupEnergy s (1 / (N : ℝ)) Z)
        ‖Impl.LaneG.Failure.posPart Z‖ U
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol =>
        hb γ a b h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) hsol⟩)
  have hw' : IsCFSolution (odeField s 1) T Z w :=
    ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
  obtain ⟨CK, -, hK⟩ := kernelBounds_rieszForce (d := d) hs0
  have hp : particlePath (odeField s 1) T Z t = w t := particlePath_eq_of_isCFSolution
    (1 / (N : ℝ)) (contDiffOn_rieszForce s) hK hs0 hw' t
  obtain ⟨K,hmax,hM⟩ := particle_max hs0 hT hN hw'
  have h0 := (hM 0 ⟨le_rfl, hT.le⟩).1
  rw [hw0] at h0
  rw [hp, inv_mul_le_iff₀ (show (0:ℝ) < N by positivity)]
  refine (track_sum (w t) Z (Φ t) (fun z => hB z t t.2)).trans ?_
  obtain ⟨hv,hx⟩ := hM t t.2
  have h1 : 0 ≤ 1 + T^2 := by positivity
  linarith only [hx, hv, mul_le_mul_of_nonneg_left h0 h1, mul_le_mul_of_nonneg_left hmax h1]

#print axioms track_bound

theorem small_modEnergy (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (ht : Tendsto b atTop (𝓝 0)) (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • r n ≤ densMeas f) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      ∫⁻ Z, ENNReal.ofReal (modEnergy s Z) ∂(Measure.pi fun _ : Fin n => r n)) atTop (𝓝 0) := by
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
  apply le_trans _ (h (b n) (hb n) hn n (r n) (by infer_instance) (hr n))
  refine mul_le_mul_right (lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_) _
  rw [sub_zero]
  exact le_abs_self _

theorem restoring_noCollision (hd : 2 ≤ d) (hf : IsProbDensity f) {b : ℝ} (hb : 0 < b)
    (r : Measure (Phase d)) [IsProbabilityMeasure r] (hr : ENNReal.ofReal b • r ≤ densMeas f)
    (N : ℕ) : ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => r), NoCollision Z := by
  have hp := restore_densMeas_isProb hf
  have hf' : IsFiniteMeasure (ENNReal.ofReal b • r) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hpi := restore_pi_mono hr N
  rw [restore_pi_smul r ENNReal.ofReal_ne_top] at hpi
  change _ ≤ prodLaw f N at hpi
  rw [prodLaw_eq_withDensity hf] at hpi
  have hz := hpi {Z | ¬ NoCollision Z}
  rw [Measure.smul_apply, smul_eq_mul, withDensity_absolutelyContinuous _ _
    (volume_collision (by omega : 1 ≤ d)), nonpos_iff_eq_zero] at hz
  rw [ae_iff]
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hb).ne')

theorem small_track (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 0))
    (r : ℕ → Measure (Phase d)) [∀ n, IsProbabilityMeasure (r n)]
    (hr : ∀ n, ENNReal.ofReal (b n) • r n ≤ densMeas f) :
    Tendsto (fun n => ENNReal.ofReal (b n) *
      track s T Φ (Measure.pi fun _ : Fin n => r n)) atTop (𝓝 0) := by
  obtain ⟨A,C,hA,hh⟩ := track_bound hd hs0 hs hf.1 hT hΦ
  have hm := small_modEnergy hd hs0 hs hf hb ht r hr
  have he := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) hm (Or.inr ENNReal.ofReal_ne_top)
  have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (ENNReal.tendsto_ofReal ht)
    (Or.inr ENNReal.ofReal_ne_top)
  have hsum := he.add hc
  simp only [ENNReal.ofReal_zero, mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [mul_left_comm (ENNReal.ofReal A), mul_comm (ENNReal.ofReal C), ← mul_add]
  refine mul_le_mul_right ?_ _
  let P := Measure.pi fun _ : Fin n => r n
  have hμ : (∫⁻ _Z, ENNReal.ofReal C ∂P) = ENNReal.ofReal C := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hμ,
    ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [restoring_noCollision hd hf.1 (hb n) (r n) (hr n) n] with Z hZ
  refine iSup_le fun t => (ENNReal.ofReal_le_ofReal (hh n hn Z hZ t)).trans ?_
  exact ENNReal.ofReal_add_le.trans (by rw [ENNReal.ofReal_mul hA])

#print axioms small_modEnergy
#print axioms restoring_noCollision
#print axioms small_track
