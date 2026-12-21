module

public import KineticRiesz.Impl.LaneH.Packet.FreeLim
public import KineticRiesz.Impl.LaneH.Packet.FlowUniq
public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Impl.LaneH.RemStab.TransportSol
public import KineticRiesz.Impl.LaneH.RemStab.PhaseField
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Impl.LaneH.Packet.Law

/-! # Lane H checked helper: lem:packet P25 (moment identity at a general coupling)
Author: worker-H (Claude Sonnet 5.5), 2026-12-16. Reviewer: to be assigned (independent of H).
For a smooth solution `f` of coupling `κ` on `[0,T]` with compact-support datum `f₀` and a characteristic flow `Φ`:
* `flowPackage`: the force `κ F[f_t]` is uniformly Lipschitz, bounded and continuous in `t` and `Φ` has the derivative clause in the shape of the
  staged `LaneA.CharFlow` lemmas (any coupling; the staged `G4b.Continue`, `GavgPush` results hard-code coupling 1 and are not used);
* `flow_mp`, `densMeas_map_flow` (P25 (b)): `Φ t` is continuous, injective and Lebesgue measure preserving and
  `densMeas (f t) = (densMeas f₀).map (Φ t)`;
* `moment_pointwise`: `B(V_t,V_t) - B(V_0,V_0) = ∫_0^t 2 κ B(V_τ, F_τ(X_τ)) dτ` along each characteristic (pointwise FTC);
* `moment_identity` (P25 (a)): integrating against `densMeas f₀` and pushing forward,
  `∫ B(V_t,V_t) dμ₀ - ∫ B(V_0,V_0) dμ₀ = 2 κ ∫_0^t ∫ B(v, F_τ(x)) d(densMeas f_τ) dτ`, with Fubini justified by a uniform bound on the support.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Filter Topology KineticRiesz
open scoped NNReal ENNReal

variable {d : ℕ}

theorem flowPackage {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) :
    ∃ L B : ℝ≥0,
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (fun x => κ • rieszFieldSmooth s (f t) x)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖κ • rieszFieldSmooth s (f t) x‖ ≤ B) ∧
      (∀ x, ContinuousOn (fun t => κ • rieszFieldSmooth s (f t) x) (Icc (0 : ℝ) T)) ∧
      (∀ z, Φ 0 z = z) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Φ u z)
        ((Φ t z).2, κ • rieszFieldSmooth s (f t) (Φ t z).1) (Icc 0 T) t) := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ 0 T f := hf
  let φ : Icc (0 : ℝ) T → Phase d → ℝ := fun i => f i
  have hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i) := fun i =>
    KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  obtain ⟨B1, hB1⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth hs hφ hdec 1
  obtain ⟨B0, hB0⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth hs hφ hdec 0
  have hLip : ∀ i, LipschitzWith (Real.toNNReal B1) (rieszFieldSmooth s (φ i)) := fun i => by
    have hc := KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs hφ hdec i
    refine lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp)) (fun x => ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', ← norm_iteratedFDeriv_one]
    exact le_max_of_le_left (hB1 i x)
  refine ⟨‖κ‖₊ * Real.toNNReal B1, ‖κ‖₊ * Real.toNNReal B0, fun t ht => ?_, fun t ht x => ?_, fun x => ?_,
    hΦ.1, fun z t ht => ?_⟩
  · exact (lipschitzWith_smul κ).comp (hLip ⟨t, ht⟩)
  · have h0 := hB0 ⟨t, ht⟩ x
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_smul, NNReal.coe_mul, Real.coe_toNNReal']
    exact mul_le_mul_of_nonneg_left (le_max_of_le_left h0) (norm_nonneg κ)
  · have hcont := KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hT
      hf'.smooth hf'.decay 0
    have hc2 : Continuous (fun t : ℝ => rieszFieldSmooth s (f (projIcc 0 T hT.le t)) x) := by
      have h1 := (continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).continuous.comp
        (hcont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => x)))
      refine h1.congr (fun t => ?_)
      simp [iteratedFDeriv_zero_eq_comp]
    refine ((continuous_const (y := κ)).smul hc2).continuousOn.congr (fun t ht => ?_)
    simp [projIcc_of_mem hT.le ht]
  · simpa using hΦ.2 z t ht


/-- continuity, injectivity and measure preservation of `Φ t` for a smooth solution of coupling `κ`. -/
theorem flow_mp {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) :
    ∀ t ∈ Icc (0 : ℝ) T, Continuous (Φ t) ∧ Function.Injective (Φ t) ∧
      MeasurePreserving (Φ t) volume volume := by
  obtain ⟨L, B, hL, hB, hm, h0, hder⟩ := flowPackage hs hT hf hΦ
  exact KineticRiesz.LaneA.charFlow_measurePreserving (F := fun t x => κ • rieszFieldSmooth s (f t) x)
    hL hB (fun x => (hm x).aestronglyMeasurable measurableSet_Icc) h0 hder

/-- **P25 (b)**: the flow pushes `densMeas f₀` forward to `densMeas (f t)` (any coupling). -/
theorem densMeas_map_flow {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    densMeas (f t) = (densMeas f₀).map (Φ t) := by
  obtain ⟨hc, hinj, hmp⟩ := flow_mp hs hT hf hΦ t ht
  have emb : MeasurableEmbedding (Φ t) := hc.measurableEmbedding hinj
  have hcomp : ∀ w, f t (Φ t w) = f₀ w :=
    KineticRiesz.Impl.LaneH.RemStab.perturbed_comp_flow (a := 0) (b := T) ⟨le_rfl, hT.le⟩
      (KineticRiesz.Impl.LaneH.RemStab.perturbed_of_smooth hf) hΦ t ht
  ext S hS
  rw [Measure.map_apply hc.measurable hS, densMeas, densMeas, withDensity_apply _ hS,
    withDensity_apply _ (hc.measurable hS), ← lintegral_indicator hS,
    ← lintegral_indicator (hc.measurable hS), ← hmp.lintegral_comp_emb emb]
  refine lintegral_congr fun w => ?_
  by_cases hw : Φ t w ∈ S
  · simp [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ Φ t ⁻¹' S from hw), hcomp w]
  · simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ Φ t ⁻¹' S from hw)]


/-- the clamped (coupling-free) field is jointly continuous. -/
theorem field_jcont0 {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ 0 T f) :
    Continuous (fun p : ℝ × Pos d => rieszFieldSmooth s (f (projIcc 0 T hT.le p.1)) p.2) := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ 0 T f := hf
  have hcont := KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hT
    hf'.smooth hf'.decay 0
  have h1 := (continuousMultilinearCurryFin0 ℝ (Pos d) (Pos d)).continuous.comp hcont
  exact h1.congr (fun p => by simp [iteratedFDeriv_zero_eq_comp])

/-- along a characteristic the (coupling-free) force is continuous in time. -/
theorem force_along_cont0 {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (z : Phase d) :
    ContinuousOn (fun τ => rieszFieldSmooth s (f τ) (Φ τ z).1) (Icc (0 : ℝ) T) := by
  obtain ⟨L, B, hL, hB, hm, h0, hder⟩ := flowPackage hs hT hf hΦ
  have hpath : ContinuousOn (fun u => Φ u z) (Icc (0 : ℝ) T) := fun u hu => (hder z u hu).continuousWithinAt
  have h := (field_jcont0 hs hT hf).comp_continuousOn
    (continuousOn_id.prodMk (continuous_fst.comp_continuousOn hpath))
  refine h.congr (fun τ hτ => ?_)
  simp [projIcc_of_mem hT.le hτ]

/-- the bilinear form `B` is symmetric. -/
theorem packetB_comm (hd : 2 ≤ d) (v w : Pos d) : packetB hd v w = packetB hd w v := by
  rw [packetB_apply, packetB_apply]; ring

/-- **P25, pointwise**: along each characteristic, `B(V_t,V_t) - B(V_0,V_0) = 2 κ ∫_0^t B(V_τ, F_τ(X_τ)) dτ`. -/
theorem moment_pointwise {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (z : Phase d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    packetB hd (Φ t z).2 (Φ t z).2 - packetB hd z.2 z.2 =
      ∫ τ in (0 : ℝ)..t, 2 * κ * packetB hd (Φ τ z).2 (rieszFieldSmooth s (f τ) (Φ τ z).1) := by
  obtain ⟨L, B, hL, hB, hm, h0, hder⟩ := flowPackage hs hT hf hΦ
  have ht0 : 0 ≤ t := ht.1
  have hpath : ContinuousOn (fun u => Φ u z) (Icc (0 : ℝ) T) := fun u hu => (hder z u hu).continuousWithinAt
  have hFc := force_along_cont0 hs hT hf hΦ z
  have hvel : ContinuousOn (fun u => (Φ u z).2) (Icc (0 : ℝ) T) := continuous_snd.comp_continuousOn hpath
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hbase : ContinuousOn (fun u => packetB hd (Φ u z).2 (Φ u z).2) (Icc (0 : ℝ) t) :=
    ((packetB hd).continuous₂.comp_continuousOn (hvel.prodMk hvel)).mono hsub
  have hint : ContinuousOn
      (fun τ => 2 * κ * packetB hd (Φ τ z).2 (rieszFieldSmooth s (f τ) (Φ τ z).1)) (Icc (0 : ℝ) t) :=
    (continuousOn_const.mul ((packetB hd).continuous₂.comp_continuousOn (hvel.prodMk hFc))).mono hsub
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt (fun u => packetB hd (Φ u z).2 (Φ u z).2)
      (2 * κ * packetB hd (Φ x z).2 (rieszFieldSmooth s (f x) (Φ x z).1)) x := by
    intro x hx
    have hxT : x ∈ Icc (0 : ℝ) T := ⟨hx.1.le, hx.2.le.trans ht.2⟩
    have hd1 : HasDerivAt (fun u => Φ u z)
        ((Φ x z).2, κ • rieszFieldSmooth s (f x) (Φ x z).1) x :=
      (hder z x hxT).hasDerivAt (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2, ht.2]))
    have hd2 : HasDerivAt (fun u => (Φ u z).2) (κ • rieszFieldSmooth s (f x) (Φ x z).1) x := by
      exact (hasFDerivAt_snd (𝕜 := ℝ) (p := Φ x z)).comp_hasDerivAt x hd1
    have h := (packetB hd).hasDerivAt_of_bilinear (u := fun u => (Φ u z).2) (v := fun u => (Φ u z).2)
      (x := x) (fun _ => hd2) (fun _ => hd2)
    convert h using 1
    have c := packetB_comm hd (rieszFieldSmooth s (f x) (Φ x z).1) (Φ x z).2
    simp [c]
    ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hbase hderiv
    (hint.intervalIntegrable_of_Icc ht0)
  rw [h0 z] at key
  exact key.symm


/-- Fubini for a time integral against a finite measure, for an integrand that is jointly measurable and a.e. bounded. -/
theorem integral_interval_swap {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℝ → α → ℝ} (huM : Measurable (Function.uncurry u)) {t : ℝ} (ht0 : 0 ≤ t) (C : ℝ)
    (hbd : ∀ᵐ z ∂μ, ∀ τ, |u τ z| ≤ C) :
    ∫ z, (∫ τ in (0 : ℝ)..t, u τ z) ∂μ = ∫ τ in (0 : ℝ)..t, (∫ z, u τ z ∂μ) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmeas : Measurable (Function.uncurry fun (z : α) (τ : ℝ) => u τ z) :=
    huM.comp measurable_swap
  have hbd2 : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioc (0 : ℝ) t))), ‖Function.uncurry (fun (z : α) (τ : ℝ) => u τ z) p‖ ≤ C := by
    have := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume.restrict (Ioc (0 : ℝ) t))
    refine (this.ae hbd).mono (fun p hp => ?_)
    simpa [Function.uncurry] using hp p.2
  have hint : Integrable (Function.uncurry fun (z : α) (τ : ℝ) => u τ z)
      (μ.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hbd2⟩
  simp only [intervalIntegral.integral_of_le ht0]
  exact integral_integral_swap hint

/-- a coupling-free uniform bound of the field of a smooth solution on `[0,T]`. -/
theorem force_bound0 {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ 0 T f) :
    ∃ B0 : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖rieszFieldSmooth s (f t) x‖ ≤ B0 := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ 0 T f := hf
  let φ : Icc (0 : ℝ) T → Phase d → ℝ := fun i => f i
  have hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i) := fun i =>
    KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  obtain ⟨B0, hB0⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth hs hφ hdec 0
  refine ⟨B0, fun t ht x => ?_⟩
  have h := hB0 ⟨t, ht⟩ x
  rwa [norm_iteratedFDeriv_zero] at h

/-- the velocity of a characteristic from a point `z` stays within `Bv` of the initial velocity on `[0,T]`. -/
theorem vel_bound {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) :
    ∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ (z : Phase d), ∀ τ ∈ Icc (0 : ℝ) T, ‖(Φ τ z).2‖ ≤ ‖z.2‖ + Bv := by
  obtain ⟨L, B, hL, hB, hm, h0, hder⟩ := flowPackage hs hT hf hΦ
  refine ⟨B * T, by positivity, fun z τ hτ => ?_⟩
  have h1 := KineticRiesz.LaneA.charFlow_vel_sub (F := fun t x => κ • rieszFieldSmooth s (f t) x)
    hB hder z (a := 0) (s := τ) le_rfl hτ.1 hτ.2
  rw [h0 z] at h1
  have h2 := norm_le_norm_add_norm_sub' (Φ τ z).2 z.2
  have hBT : (B : ℝ) * (τ - 0) ≤ B * T := mul_le_mul_of_nonneg_left (by linarith [hτ.2]) B.2
  linarith

/-- the characteristic from a fixed point, with time clamped to `[0,T]`, is continuous in time. -/
theorem flow_clamp_cont {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (z : Phase d) :
    Continuous (fun τ : ℝ => Φ (projIcc 0 T hT.le τ) z) := by
  obtain ⟨L, B, hL, hB, hm, h0, hder⟩ := flowPackage hs hT hf hΦ
  have hc' : Continuous (fun u : Icc (0 : ℝ) T => Φ u z) :=
    continuousOn_iff_continuous_domRestrict.1 (fun u hu => (hder z u hu).continuousWithinAt)
  exact hc'.comp (continuous_projIcc (h := hT.le))

/-- the clamped moment integrand `2 κ B(V_τ, F_τ(X_τ))` (time clamped to `[0,T]` so that it is globally defined). -/
noncomputable def momU (hd : 2 ≤ d) (s κ T : ℝ) (hT : 0 < T) (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d)
    (τ : ℝ) (z : Phase d) : ℝ :=
  2 * κ * packetB hd (Φ (projIcc 0 T hT.le τ) z).2
    (rieszFieldSmooth s (f (projIcc 0 T hT.le τ)) (Φ (projIcc 0 T hT.le τ) z).1)

theorem momU_cont_tau {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (z : Phase d) :
    Continuous (fun τ : ℝ => momU hd s κ T hT f Φ τ z) := by
  have hFh := field_jcont0 hs hT hf
  have hΨz := flow_clamp_cont hs hT hf hΦ z
  have h1 : Continuous (fun τ : ℝ => (Φ (projIcc 0 T hT.le τ) z).2) := continuous_snd.comp hΨz
  have h3 : Continuous (fun τ : ℝ => ((τ, (Φ (projIcc 0 T hT.le τ) z).1) : ℝ × Pos d)) :=
    continuous_id.prodMk (continuous_fst.comp hΨz)
  have h2 := hFh.comp h3
  unfold momU
  exact continuous_const.mul ((continuous_const.clm_apply h1).clm_apply h2)

theorem momU_meas_z {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (τ : ℝ) :
    Measurable (momU hd s κ T hT f Φ τ) := by
  have hFh := field_jcont0 hs hT hf
  have hΨt : Continuous (Φ (projIcc 0 T hT.le τ)) :=
    (flow_mp hs hT hf hΦ (projIcc 0 T hT.le τ) (projIcc 0 T hT.le τ).2).1
  have h1 : Continuous (fun z : Phase d => (Φ (projIcc 0 T hT.le τ) z).2) := continuous_snd.comp hΨt
  have h3 : Continuous (fun z : Phase d => ((τ, (Φ (projIcc 0 T hT.le τ) z).1) : ℝ × Pos d)) :=
    continuous_const.prodMk (continuous_fst.comp hΨt)
  have h2 := hFh.comp h3
  unfold momU
  exact (continuous_const.mul ((continuous_const.clm_apply h1).clm_apply h2)).measurable

theorem momU_jmeas {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) :
    Measurable (Function.uncurry (momU hd s κ T hT f Φ)) :=
  measurable_uncurry_of_continuous_of_measurable (momU_cont_tau hd hs hT hf hΦ) (momU_meas_z hd hs hT hf hΦ)

/-- the clamped moment integrand is bounded uniformly in `τ` for initial points of bounded velocity. -/
theorem momU_bound {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (R : ℝ) :
    ∃ C : ℝ, ∀ z : Phase d, ‖z.2‖ ≤ R → ∀ τ, |momU hd s κ T hT f Φ τ z| ≤ C := by
  obtain ⟨B0, hB0⟩ := force_bound0 hs hf
  obtain ⟨Bv, hBv0, hBv⟩ := vel_bound hs hT hf hΦ
  refine ⟨|2 * κ| * (2 * ((|R| + Bv) * B0)), fun z hz τ => ?_⟩
  have hτ := (projIcc 0 T hT.le τ).2
  have hv : ‖(Φ (projIcc 0 T hT.le τ) z).2‖ ≤ |R| + Bv := by
    have h1 := hBv z _ hτ
    have h2 : ‖z.2‖ ≤ |R| := hz.trans (le_abs_self R)
    linarith
  have hF := hB0 _ hτ ((Φ (projIcc 0 T hT.le τ) z).1)
  have hB2 := abs_packetB_le hd (Φ (projIcc 0 T hT.le τ) z).2
    (rieszFieldSmooth s (f (projIcc 0 T hT.le τ)) (Φ (projIcc 0 T hT.le τ) z).1)
  have hB3 : |packetB hd (Φ (projIcc 0 T hT.le τ) z).2
      (rieszFieldSmooth s (f (projIcc 0 T hT.le τ)) (Φ (projIcc 0 T hT.le τ) z).1)| ≤
      2 * ((|R| + Bv) * B0) :=
    hB2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hv hF (norm_nonneg _) ((norm_nonneg _).trans hv)) (by norm_num))
  unfold momU
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hB3 (abs_nonneg _)

theorem slice_cont {s κ T : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ 0 T f) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) T) : Continuous (rieszFieldSmooth s (f τ)) := by
  have h := (field_jcont0 hs hT hf).comp
    (continuous_const.prodMk continuous_id : Continuous fun x : Pos d => ((τ, x) : ℝ × Pos d))
  refine h.congr (fun x => ?_)
  simp [projIcc_of_mem hT.le hτ]

/-- the pushforward form of the transported moment integrand at time `τ`. -/
theorem moment_slice {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) T) :
    ∫ z, packetB hd (Φ τ z).2 (rieszFieldSmooth s (f τ) (Φ τ z).1) ∂(densMeas f₀) =
      ∫ y, packetB hd y.2 (rieszFieldSmooth s (f τ) y.1) ∂(densMeas (f τ)) := by
  have hslice := slice_cont hs hT hf hτ
  have hcontg : Continuous (fun y : Phase d => packetB hd y.2 (rieszFieldSmooth s (f τ) y.1)) :=
    (continuous_const.clm_apply continuous_snd).clm_apply (hslice.comp continuous_fst)
  rw [densMeas_map_flow hs hT hf hΦ hτ,
    integral_map (flow_mp hs hT hf hΦ τ hτ).1.measurable.aemeasurable hcontg.aestronglyMeasurable]

/-- the initial measure of a smooth solution with compact-support datum is finite. -/
theorem densMeas_init_finite {s κ T : ℝ} (hT : 0 < T) {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hc : HasCompactSupport f₀) : IsFiniteMeasure (densMeas f₀) := by
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ 0 T f := hf
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hf0cont : Continuous f₀ := by
    have h := KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice h0T hf'.smooth
    rw [hf'.initial] at h
    exact h.continuous
  have hint0 : Integrable f₀ := hf0cont.integrable_of_hasCompactSupport hc
  unfold densMeas
  exact isFiniteMeasure_withDensity_ofReal hint0.hasFiniteIntegral

/-- **P25 (a)**: the moment identity, integrated against the initial measure and transported to `densMeas (f τ)`:
`∫ B(V_t,V_t) dμ₀ - ∫ B(V_0,V_0) dμ₀ = 2κ ∫_0^t ∫ B(v, F_τ(x)) d(densMeas f_τ) dτ`. -/
theorem moment_identity {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (hc : HasCompactSupport f₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ z, packetB hd (Φ t z).2 (Φ t z).2 ∂(densMeas f₀) - ∫ z, packetB hd z.2 z.2 ∂(densMeas f₀) =
      2 * κ * ∫ τ in (0 : ℝ)..t,
        ∫ z, packetB hd z.2 (rieszFieldSmooth s (f τ) z.1) ∂(densMeas (f τ)) := by
  obtain ⟨L, B, hL, hB, hm, h0, hder⟩ := flowPackage hs hT hf hΦ
  obtain ⟨Bv, hBv0, hBv⟩ := vel_bound hs hT hf hΦ
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have ht0 : 0 ≤ t := ht.1
  have hfin := densMeas_init_finite hT hf hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  have hae : ∀ᵐ z ∂(densMeas f₀), z ∈ tsupport f₀ := by
    rw [ae_iff]
    exact densMeas_compl_tsupport f₀
  have hz2 : ∀ z ∈ tsupport f₀, ‖z.2‖ ≤ |R| := fun z hz => by
    have h1 : ‖z‖ ≤ R := by simpa using hR hz
    exact ((norm_snd_le z).trans h1).trans (le_abs_self R)
  -- bounded integrands on the support
  obtain ⟨C, hC⟩ := momU_bound hd hs hT hf hΦ |R|
  have hbd : ∀ᵐ z ∂(densMeas f₀), ∀ τ, |momU hd s κ T hT f Φ τ z| ≤ C :=
    hae.mono (fun z hz τ => hC z (hz2 z hz) τ)
  have hswap := integral_interval_swap (μ := densMeas f₀) (momU_jmeas hd hs hT hf hΦ) ht0 C hbd
  have hpt : ∀ z : Phase d, packetB hd (Φ t z).2 (Φ t z).2 - packetB hd z.2 z.2 =
      ∫ τ in (0 : ℝ)..t, momU hd s κ T hT f Φ τ z := fun z => by
    rw [moment_pointwise hd hs hT hf hΦ z ht]
    refine intervalIntegral.integral_congr (fun τ hτ => ?_)
    have hτ' : τ ∈ Icc (0 : ℝ) T := by
      rw [uIcc_of_le ht0] at hτ
      exact ⟨hτ.1, hτ.2.trans ht.2⟩
    simp [momU, projIcc_of_mem hT.le hτ']
  -- integrability of the two moment integrands
  have hintV : ∀ τ ∈ Icc (0 : ℝ) T,
      Integrable (fun z => packetB hd (Φ τ z).2 (Φ τ z).2) (densMeas f₀) := by
    intro τ hτ
    have hΨ := (flow_mp hs hT hf hΦ τ hτ).1
    have hcont : Continuous (fun z => packetB hd (Φ τ z).2 (Φ τ z).2) :=
      (continuous_const.clm_apply (continuous_snd.comp hΨ)).clm_apply (continuous_snd.comp hΨ)
    refine ⟨hcont.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (C := 2 * ((|R| + Bv) * (|R| + Bv))) (hae.mono (fun z hz => ?_))⟩
    have hv : ‖(Φ τ z).2‖ ≤ |R| + Bv := (hBv z τ hτ).trans (add_le_add_left (hz2 z hz) Bv)
    have := abs_packetB_le hd (Φ τ z).2 (Φ τ z).2
    rw [Real.norm_eq_abs]
    exact this.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hv hv (norm_nonneg _) ((norm_nonneg _).trans hv)) (by norm_num))
  have hintV0 : Integrable (fun z : Phase d => packetB hd z.2 z.2) (densMeas f₀) := by
    have := hintV 0 h0T
    simpa [h0] using this
  have hL : ∫ z, packetB hd (Φ t z).2 (Φ t z).2 ∂(densMeas f₀) - ∫ z, packetB hd z.2 z.2 ∂(densMeas f₀) =
      ∫ z, (∫ τ in (0 : ℝ)..t, momU hd s κ T hT f Φ τ z) ∂(densMeas f₀) := by
    rw [← integral_sub (hintV t ht) hintV0]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hL, hswap, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun τ hτ => ?_)
  have hτ' : τ ∈ Icc (0 : ℝ) T := by
    rw [uIcc_of_le ht0] at hτ
    exact ⟨hτ.1, hτ.2.trans ht.2⟩
  show ∫ z, momU hd s κ T hT f Φ τ z ∂(densMeas f₀) = _
  have hm : ∀ z, momU hd s κ T hT f Φ τ z =
      2 * κ * packetB hd (Φ τ z).2 (rieszFieldSmooth s (f τ) (Φ τ z).1) := fun z => by
    simp [momU, projIcc_of_mem hT.le hτ']
  simp only [hm]
  rw [integral_const_mul, moment_slice hd hs hT hf hΦ hτ']

end KineticRiesz.Impl.LaneH.Packet

end
