module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC5
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICForceSplit
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICTailForce

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Filter Set Metric KineticRiesz
open KineticRiesz.Impl.LaneI X7gIC5
open KineticRiesz.Impl.LaneK.X7gJoint KineticRiesz.Impl.LaneK.X7gGP5a
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def timeSlab (b : ℝ) : Measure ℝ := volume.restrict (Ioo 0 b)

@[expose] def labelWeight {d : ℕ} (f₀ : Phase d → ℝ) (A : Set (Phase d)) : ℝ≥0∞ :=
  ∫⁻ z in A, ENNReal.ofReal (f₀ z)

@[expose] def IC8DensConstant (d : ℕ) (S : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal S * ENNReal.ofReal ((2 * Real.sqrt d) ^ d) * volume (ball (0 : Pos d) 1)

@[expose] def IC8LowConstant (d : ℕ) (s S : ℝ) : ℝ≥0∞ :=
  IC8DensConstant d S * (∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) + 1

theorem IC8LowConstant_finite {d : ℕ} {s S : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < (d : ℝ)) :
    IC8LowConstant d s S ≠ ⊤ := by
  unfold IC8LowConstant IC8DensConstant
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) measure_ball_lt_top.ne)
      (KineticRiesz.Impl.LaneD.X7g.lintegral_unitBall_rieszForce_lt_top hs0 hsd).ne,
      ENNReal.one_ne_top⟩

/-- Actual inverse-flow data used in the label-tail calculation, with the transport test identity
for every measurable label cut. The fields are proved from the smooth solution. -/
structure IC8Context (s : ℝ) (f₀ : Phase d → ℝ) (b : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (Yi : ℝ → Phase d → Phase d) : Prop where
  inv : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w
  cont : Continuous (Function.uncurry Yi)
  data_cont : Continuous f₀
  test : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) b → ∀ {A : Set (Phase d)}, MeasurableSet A →
      ∀ {ψ : Pos d → ℝ≥0∞}, Measurable ψ →
        ∫⁻ x, labelDensityE A f₀ Yi t x * ψ x =
          ∫⁻ z in A, ENNReal.ofReal (f₀ z) * ψ (Φ t z).1
  space : ∀ t ∈ Icc (0 : ℝ) b, ContDiff ℝ 1 (spatialDensity (f t)) ∧
      HasCompactSupport (spatialDensity (f t)) ∧ (∀ x, 0 ≤ spatialDensity (f t) x)
  fullDensity : ∀ t ∈ Icc (0 : ℝ) b, ∀ x,
      labelDensityE univ f₀ Yi t x = ENNReal.ofReal (spatialDensity (f t) x)

theorem ic8Context_of_solution {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (hc₀ : HasCompactSupport f₀)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∃ Yi, IC8Context s f₀ b f Φ Yi := by
  have hs : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  obtain ⟨Y, Yi, hYc, hYic, hinv, hinitial, hΦY, hmp⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h := (LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf.smooth).continuous
    rwa [hf.initial] at h
  obtain ⟨R,C,hR0,hC0,hpos,hsupp,hbd,hpush⟩ := X7gIC3Flow.flow_facts hs hp.1 hc₀ hb hf hΦ
  refine ⟨Yi, ?_, hYic, hf0c, ?_, ?_, ?_⟩
  · intro t ht
    rw [funext (hΦY t ht)]
    exact hinv t
  · intro t ht A hA ψ hψ
    have hYct : Continuous (Y t) :=
      hYc.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Phase d => (t,z)))
    have hYict : Continuous (Yi t) :=
      hYic.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Phase d => (t,z)))
    let e : Phase d ≃ₜ Phase d :=
      { toFun := Y t, invFun := Yi t, left_inv := (hinv t).1, right_inv := (hinv t).2,
        continuous_toFun := hYct, continuous_invFun := hYict }
    rw [funext (hΦY t ht)]
    exact labelDensityE_test hA hf0c.measurable hYict.measurable (hinv t).1 e.measurableEmbedding (hmp t) hψ
  · intro t ht
    have hreg := KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf.smooth
    obtain ⟨h1, hc⟩ := X7gIC3Meas.rho_facts hreg (hpos t ht) (hsupp t ht) (hbd t ht)
    exact ⟨h1, hc, fun x => integral_nonneg fun v => hpos t ht (x,v)⟩
  · intro t ht x
    have he (v : Pos d) : f₀ (Yi t (x,v)) = f t (x,v) := by
      have h := (hinitial t ht (Yi t (x,v))).symm
      rwa [(hinv t).2] at h
    have hreg := KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf.smooth
    have hmeas : Measurable (fun v => f t (x,v)) := hreg.continuous.measurable.comp measurable_prodMk_left
    have hI := X7gIC5Meas.integrable_of_bdd (μ := volume) hmeas
      (R := R) (C := C)
      (fun v hv => (norm_snd_le (x,v)).trans (hsupp t ht _ hv))
      (fun v => by rw [abs_of_nonneg (hpos t ht (x,v))]; exact hbd t ht _)
    unfold labelDensityE spatialDensity
    simp only [indicator_univ, he]
    exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun v => hpos t ht (x,v))).symm

theorem ic8_context_mass {s : ℝ} {f₀ : Phase d → ℝ} {b : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {Yi : ℝ → Phase d → Phase d}
    (h : IC8Context s f₀ b f Φ Yi) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b)
    {A : Set (Phase d)} (hA : MeasurableSet A) :
    ∫⁻ x, labelDensityE A f₀ Yi t x = labelWeight f₀ A := by
  simpa only [mul_one, labelWeight] using h.test ht hA (ψ := fun _ => 1) measurable_const

theorem labelWeight_le_one {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (A : Set (Phase d)) :
    labelWeight f₀ A ≤ 1 := by
  unfold labelWeight
  have h0 : ∫⁻ z, ENNReal.ofReal (f₀ z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp.2.1 (ae_of_all _ hp.1), hp.2.2, ENNReal.ofReal_one]
  rw [← h0]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

theorem ic8_context_cost {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hn : ∀ z, 0 ≤ f₀ z) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d} (h : IC8Context s f₀ b f Φ Yi)
    {A : Set (Phase d)} (hA : MeasurableSet A) :
    (∫⁻ t, (∫⁻ x, labelDensityE A f₀ Yi t x *
        ‖rieszFieldSmooth s (f t) x‖ₑ) ∂(timeSlab b)) =
      phaseCost (s := s) (b := b) f₀ f Φ A := by
  unfold timeSlab
  calc
    _ = (∫⁻ t in Ioo (0 : ℝ) b, ∫⁻ z in A, ENNReal.ofReal (f₀ z) *
        ENNReal.ofReal (‖rieszFieldSmooth s (f t) (Φ t z).1‖)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' : t ∈ Icc (0 : ℝ) b := Ioo_subset_Icc_self ht
      have hFt : Continuous (rieszFieldSmooth s (f t)) := by
        have h := (continuous_field_pr hs0 hsd hb hf).comp
          (continuous_const.prodMk continuous_id : Continuous (fun x : Pos d => (t,x)))
        change Continuous (fun x : Pos d => rieszFieldSmooth s (f (pr b hb t)) x) at h
        rwa [pr_eq_self hb ht'] at h
      simp_rw [ofReal_norm]
      exact h.test ht' hA hFt.measurable.enorm
    _ = _ := by
      rw [label_time_cost hs0 hsd h.data_cont.measurable hn hb hf hΦ hA]
      unfold phaseCost
      exact lintegral_congr fun _ => by rw [mul_comm]

end KineticRiesz.Impl.LaneF.ContinuumUltra
