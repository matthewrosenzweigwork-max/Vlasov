module

public import KineticRiesz.Impl.LaneH.Packet.FreeLim
public import KineticRiesz.Impl.LaneH.Packet.FreeSymm
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneD.LocalLimitField
public import KineticRiesz.Frozen.Shared.freeFlow
public import KineticRiesz.Frozen.Shared.densMeas

/-! # Lane H checked helper: lem:packet P28 (b) (free transport of the datum; source l.7634-7646)
Author: worker-H (Claude Sonnet 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12...), node P28 (free computation). Part (b): the free density
`f_t(x, v) = f₀(x - t v, v)` and the discharge of every regularity hypothesis of `FreeSymm.tendsto_free_integrand_symm` for it.
* `shearHomeo t`, `measurePreserving_freeFlow t`: the free flow `(x, v) ↦ (x + t v, v)` is a measure-preserving homeomorphism;
* `shearDens f₀ t` (= `f₀ ∘ freeFlow (-t)`): smooth (`contDiff_shearDens`), compactly supported (`hasCompactSupport_shearDens`),
  `densMeas (shearDens f₀ t) = (densMeas f₀).map (freeFlow t)` (`densMeas_shearDens`);
* `regularity_of_smooth_compact`: for smooth compactly supported `f`, `spatialDensity f` is `C¹` with compact support and
  `rieszFieldSmooth s f` is continuous (staged `SpatialDecay.decayAll_spatialDensity`, `LocalLimit.continuous_rieszFieldSmooth_family`);
* `tendsto_free_integrand_shear`: `tendsto_free_integrand_symm` for `f = shearDens f₀ t` with no remaining regularity hypothesis.
Discharges C's binding condition on P26/P27 (REVIEW_H_P26P27: "P28/P29 prove the free-density regularity, including continuity of the field").
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Metric Filter Topology KineticRiesz

variable {d : ℕ}

/-- The free flow as a homeomorphism of phase space. -/
@[expose] noncomputable def shearHomeo (t : ℝ) : Phase d ≃ₜ Phase d where
  toFun := freeFlow t
  invFun := freeFlow (-t)
  left_inv z := by simp [freeFlow]
  right_inv z := by simp [freeFlow]
  continuous_toFun := by unfold freeFlow; fun_prop
  continuous_invFun := by unfold freeFlow; fun_prop

/-- The free transport of a density: `f_t(x, v) = f₀(x - t v, v)`. -/
@[expose] noncomputable def shearDens (f₀ : Phase d → ℝ) (t : ℝ) (z : Phase d) : ℝ := f₀ (z.1 - t • z.2, z.2)

theorem shearDens_eq (f₀ : Phase d → ℝ) (t : ℝ) (z : Phase d) :
    shearDens f₀ t z = f₀ (freeFlow (-t) z) := by
  simp [shearDens, freeFlow, sub_eq_add_neg, neg_smul]

theorem contDiff_shearDens {f₀ : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shearDens f₀ t) :=
  hf.comp (by fun_prop)

theorem hasCompactSupport_shearDens {f₀ : Phase d → ℝ} (hc : HasCompactSupport f₀) (t : ℝ) :
    HasCompactSupport (shearDens f₀ t) := by
  have : shearDens f₀ t = f₀ ∘ (shearHomeo (d := d) (-t)) := by
    funext z; rw [shearDens_eq]; rfl
  rw [this]
  exact hc.comp_homeomorph _

theorem decay_of_compact {g : Phase d → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖ ≤ C := by
  intro k L
  have hck : Continuous (fun z : Phase d => ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖) :=
    (continuous_norm.pow L).mul (hg.continuous_iteratedFDeriv (by simp)).norm
  have hcs : HasCompactSupport (fun z : Phase d => ‖z‖ ^ L * ‖iteratedFDeriv ℝ k g z‖) :=
    (hc.iteratedFDeriv k).norm.mul_left
  obtain ⟨C, hC⟩ := hck.bounded_above_of_compact_support hcs
  exact ⟨C, fun z => (Real.le_norm_self _).trans (hC z)⟩

/-- The regularity facts for a smooth compactly supported phase-space function that
`FreeSymm.tendsto_free_integrand_symm` needs. -/
theorem regularity_of_smooth_compact {s : ℝ} (hs : 0 < s) (hsd : s < d) {f : Phase d → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    ContDiff ℝ 1 (spatialDensity f) ∧ HasCompactSupport (spatialDensity f) ∧
      Continuous (rieszFieldSmooth s f) := by
  have hdec := decay_of_compact hf hc
  have hdecU : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) (z : Phase d), ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ z => hC z⟩
  refine ⟨?_, ?_, ?_⟩
  · have hD := KineticRiesz.Impl.LaneD.SpatialDecay.decayAll_spatialDensity (ι := Unit)
      (φ := fun _ => f) (fun _ => hf) hdecU 0
    exact (hD.1 ()).of_le (by exact_mod_cast le_top)
  · refine HasCompactSupport.intro (K := Prod.fst '' tsupport f) (hc.isCompact.image continuous_fst)
      (fun x hx => ?_)
    unfold spatialDensity
    have h0 : ∀ v, f (x, v) = 0 := fun v => by
      by_contra hv
      exact hx ⟨(x, v), subset_tsupport _ (Function.mem_support.2 hv), rfl⟩
    simp [h0]
  · have hφc : ∀ m : ℕ, Continuous (fun p : Unit × Phase d => iteratedFDeriv ℝ m ((fun _ : Unit => f) p.1) p.2) :=
      fun m => (hf.continuous_iteratedFDeriv (by simp)).comp continuous_snd
    have h := KineticRiesz.Impl.LaneD.LocalLimit.continuous_rieszFieldSmooth_family (ι := Unit)
      (Or.inl ⟨hs, hsd⟩) (φ := fun _ => f) (fun _ => hf) hdecU hφc
    have h' : Continuous (Function.uncurry fun _ : Unit => rieszFieldSmooth s f) := h
    exact Continuous.uncurry_left () h'

theorem measurePreserving_freeFlow (t : ℝ) :
    MeasurePreserving (freeFlow (d := d) t) volume volume := by
  have h1 : MeasurePreserving (fun p : Pos d × Pos d => (p.1, p.2 + t • p.1))
      ((volume : Measure (Pos d)).prod (volume : Measure (Pos d)))
      ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))) := by
    refine MeasurePreserving.skew_product (μa := volume) (μb := volume) (μc := volume)
      (μd := volume) (f := id) (g := fun v x => x + t • v) (MeasurePreserving.id volume) ?_ ?_
    · fun_prop
    · exact Filter.Eventually.of_forall fun v => map_add_right_eq_self volume (t • v)
  have h2 : MeasurePreserving (Prod.swap : Pos d × Pos d → Pos d × Pos d)
      ((volume : Measure (Pos d)).prod (volume : Measure (Pos d)))
      ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))) :=
    Measure.measurePreserving_swap
  have h3 := h2.comp (h1.comp h2)
  have e : (freeFlow (d := d) t) =
      (Prod.swap ∘ ((fun p : Pos d × Pos d => (p.1, p.2 + t • p.1)) ∘ Prod.swap)) := by
    funext z; simp [freeFlow]
  rw [e]
  exact h3

/-- Density of the transported measure: `densMeas f_t = (freeFlow t)_# densMeas f₀`. -/
theorem densMeas_shearDens (f₀ : Phase d → ℝ) (t : ℝ) :
    densMeas (shearDens f₀ t) = (densMeas f₀).map (freeFlow t) := by
  have hm : Measurable (freeFlow (d := d) t) := (shearHomeo t).continuous.measurable
  ext S hS
  rw [Measure.map_apply hm hS, densMeas, densMeas, withDensity_apply _ hS,
    withDensity_apply _ (hm hS)]
  have hmp := measurePreserving_freeFlow (d := d) t
  have hemb : MeasurableEmbedding (freeFlow (d := d) t) := (shearHomeo t).measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hemb (fun z => ENNReal.ofReal (shearDens f₀ t z)) S]
  refine setLIntegral_congr_fun (hm hS) fun w _ => ?_
  have : shearDens f₀ t (freeFlow t w) = f₀ w := by
    rw [shearDens_eq]; congr 1; simp [freeFlow]
  rw [this]

theorem integrable_norm_snd_densMeas {f : Phase d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hfi : Integrable f) :
    Integrable (fun z : Phase d => ‖z.2‖) (densMeas f) := by
  have hfin : IsFiniteMeasure (densMeas f) := isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ tsupport f, ‖z.2‖ ≤ R := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    exact ⟨R, fun z hz => (norm_snd_le z).trans (hR z hz)⟩
  refine Integrable.of_bound (C := R) measurable_snd.norm.aestronglyMeasurable ?_
  rw [densMeas, ae_withDensity_iff (by fun_prop)]
  refine Filter.Eventually.of_forall fun z hz => ?_
  have hz' : f z ≠ 0 := by
    intro h0
    exact hz (by simp [h0])
  rw [norm_norm]
  exact hR z (subset_tsupport _ (Function.mem_support.2 hz'))

/-- P28 (b): the free-integrand symmetrisation of `FreeSymm` for the free transport of any smooth,
compactly supported, nonnegative phase-space density. All regularity hypotheses of
`tendsto_free_integrand_symm` are discharged. -/
theorem tendsto_free_integrand_shear (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (B : Pos d →L[ℝ] Pos d →L[ℝ] ℝ) {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hc : HasCompactSupport f₀) (t : ℝ) :
    Tendsto (fun η => (1 / 2) * ∫ p, B (p.1.2 - p.2.2)
        ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))
        ∂((densMeas (shearDens f₀ t)).prod (densMeas (shearDens f₀ t)))) (𝓝[>] 0)
      (𝓝 (∫ z, B z.2 (rieszFieldSmooth s (shearDens f₀ t) z.1) ∂(densMeas (shearDens f₀ t)))) := by
  have hft := contDiff_shearDens hf t
  have hfc := hasCompactSupport_shearDens hc t
  have hfi : Integrable (shearDens f₀ t) := hft.continuous.integrable_of_hasCompactSupport hfc
  obtain ⟨hρ, hρc, hF⟩ := regularity_of_smooth_compact hs hsd hft hfc
  exact tendsto_free_integrand_symm hd hs hsd B
    (fun z => by rw [shearDens_eq]; exact hf0 _) hft.continuous.measurable hfi
    (integrable_norm_snd_densMeas hft.continuous hfc hfi) hρ hρc hF

/-- The free density of the two-blob datum at time `t`. -/
@[expose] noncomputable def freeDens (hd : 2 ≤ d) (r t : ℝ) : Phase d → ℝ := shearDens (datum hd r) t

theorem tendsto_free_integrand_freeDens (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (B : Pos d →L[ℝ] Pos d →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Tendsto (fun η => (1 / 2) * ∫ p, B (p.1.2 - p.2.2)
        ({y : Pos d | η < ‖y‖}.indicator (rieszForce s) (p.1.1 - p.2.1))
        ∂((densMeas (freeDens hd r t)).prod (densMeas (freeDens hd r t)))) (𝓝[>] 0)
      (𝓝 (∫ z, B z.2 (rieszFieldSmooth s (freeDens hd r t) z.1) ∂(densMeas (freeDens hd r t)))) :=
  tendsto_free_integrand_shear hd hs hsd B (datum_isProbDensity hd hr).1 (datum_contDiff hd r)
    (datum_hasCompactSupport hd hr) t

end KineticRiesz.Impl.LaneH.Packet
