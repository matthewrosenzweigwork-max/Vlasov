module

public import KineticRiesz.Impl.LaneW.Packet.FreeLimitAux
public import KineticRiesz.Impl.LaneH.Packet.MomentId
public import KineticRiesz.Impl.LaneH.Packet.FreeFlow
public import KineticRiesz.Impl.LaneH.RemStab.Clause3
public import KineticRiesz.Impl.LaneH.G4b.FrameExtField

/-! # Lane W (Claude Sonnet 5.5): lem:packet P29, deterministic bricks for S-L1 `pointwise_free_limit`
Author: lane W, 2026-12-16.  Reviewer: Q.  Statement text: `notes/SL1_pointwise_free_limit_stmt.lean.txt` (H fit check FIT, SL_FIT_CHECK c4a3f9b4).
* `norm_freeFlow_le`, `freeFlow_neg_cancel`: the free flow `(x, v) ↦ (x + t v, v)` grows norms by at most `1 + t`;
* `fderiv_eq_zero_of_far`, `integrable_slice`: a function vanishing off a ball has zero derivative there; slices of compactly supported continuous functions are integrable;
* `support_slice_le`: uniform support radius of a coupling-`κ` solution at time `t` from the closeness `‖Φ_t - freeFlow t‖ ≤ ε₁` of its characteristic flow (the flow is continuous, injective and
  measure preserving by P25, so its range has full measure, and `f_t ∘ Φ_t = f₀`);
* `free_slice`: the P25 (b)-type pullback of the free integral, `densMeas (shearDens f₀ t) = (freeFlow t)_# (densMeas f₀)`;
* `field_close`: the force of a solution slice and of the free density differ by at most `ε K` at `‖x‖ ≤ R` if their `C¹` norms differ by `ε` and both are supported in `B̄(0,R)`
  (`K` depends on `s, d, R` only; staged `force_diff_le_of_C1`).
Reuse (provenance): lane H `Packet.MomentId` (`flow_mp`; R401), `Packet.FreeFlow` (`shearDens`, `densMeas_shearDens`, `regularity_of_smooth_compact`, `decay_of_compact`, ...), `RemStab.Clause3.force_diff_le_of_C1`,
`RemStab.TransportSol.perturbed_comp_flow`, `G4b.FrameExtField.integrable_force_of_decay`, `LaneA.CharFlow.ae_mem_range_of_mp`.  No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneW.Packet

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.Impl.LaneH.Packet

variable {d : ℕ}

theorem norm_freeFlow_le {t : ℝ} (ht : 0 ≤ t) (z : Phase d) : ‖freeFlow t z‖ ≤ (1 + t) * ‖z‖ := by
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h0 : 0 ≤ ‖z‖ := norm_nonneg _
  unfold freeFlow
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖z.1 + t • z.2‖ ≤ ‖z.1‖ + ‖t • z.2‖ := norm_add_le _ _
      _ = ‖z.1‖ + t * ‖z.2‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      _ ≤ (1 + t) * ‖z‖ := by nlinarith
  · show ‖z.2‖ ≤ (1 + t) * ‖z‖
    nlinarith

theorem freeFlow_neg_cancel (t : ℝ) (y : Phase d) : freeFlow t (freeFlow (-t) y) = y := by
  simp [freeFlow]

theorem fderiv_eq_zero_of_far {g : Phase d → ℝ} {R : ℝ} (hg : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) {z : Phase d}
    (hz : R < ‖z‖) : fderiv ℝ g z = 0 := by
  have hev : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    by_contra h
    exact absurd (hg y h) (not_le.2 hy)
  rw [hev.fderiv_eq]
  simp

theorem integrable_slice {g : Phase d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (x : Pos d) :
    Integrable (fun v => g (x, v)) := by
  have hcs : HasCompactSupport (fun v : Pos d => g (x, v)) := by
    refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) (fun v hv => ?_)
    by_contra h
    exact hv ⟨(x, v), subset_tsupport _ h, rfl⟩
  exact (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hcs

/-- uniform support radius of the time slice of a coupling-`κ` solution, from the closeness of its flow to the free flow. -/
theorem support_slice_le {s κ T t : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf : IsSmoothRieszSol s κ f₀ 0 T f) (hΦ : IsSmoothCharFlow s κ f 0 T Φ) (ht : t ∈ Icc (0 : ℝ) T)
    {R0 ε1 : ℝ} (hR0 : ∀ w, f₀ w ≠ 0 → ‖w‖ ≤ R0) (hclose : ∀ w, ‖Φ t w - freeFlow t w‖ ≤ ε1) :
    ∀ y, f t y ≠ 0 → ‖y‖ ≤ (1 + t) * R0 + ε1 := by
  intro y hy
  by_contra hlt
  push Not at hlt
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ 0 T f := hf
  have hcont : Continuous (f t) :=
    (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth).continuous
  set U : Set (Phase d) := {y' | (1 + t) * R0 + ε1 < ‖y'‖} ∩ {y' | f t y' ≠ 0} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_ne_fun hcont continuous_const)
  have hpos : 0 < volume U := hUo.measure_pos volume ⟨y, hlt, hy⟩
  obtain ⟨hc, hinj, hmp⟩ := flow_mp hs hT hf hΦ t ht
  have hae := KineticRiesz.LaneA.ae_mem_range_of_mp hc hinj hmp
  obtain ⟨y', ⟨hy1, hy2⟩, w, rfl⟩ : ∃ y' ∈ U, y' ∈ range (Φ t) := by
    by_contra hno
    push Not at hno
    exact hpos.ne' (measure_mono_null (fun y' hy' => hno y' hy') (ae_iff.1 hae))
  have hcomp := KineticRiesz.Impl.LaneH.RemStab.perturbed_comp_flow (a := 0) (b := T) ⟨le_rfl, hT.le⟩
    (KineticRiesz.Impl.LaneH.RemStab.perturbed_of_smooth hf) hΦ t ht w
  have hw : f₀ w ≠ 0 := by
    rw [← hcomp]
    exact hy2
  have h1 := hR0 w hw
  have h2 := hclose w
  have h3 := norm_freeFlow_le ht.1 w
  have h4 : ‖Φ t w‖ ≤ ‖freeFlow t w‖ + ‖Φ t w - freeFlow t w‖ := by
    simpa using norm_add_le (freeFlow t w) (Φ t w - freeFlow t w)
  have h5 : (1 + t) * ‖w‖ ≤ (1 + t) * R0 := mul_le_mul_of_nonneg_left h1 (by linarith [ht.1])
  have hy1' : (1 + t) * R0 + ε1 < ‖Φ t w‖ := hy1
  linarith

/-- the free integral pulled back to the datum measure. -/
theorem free_slice (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hc : HasCompactSupport f₀) (t : ℝ) :
    ∫ y, packetB hd y.2 (rieszFieldSmooth s (shearDens f₀ t) y.1) ∂(densMeas (shearDens f₀ t)) =
      ∫ z, packetB hd (freeFlow t z).2 (rieszFieldSmooth s (shearDens f₀ t) (freeFlow t z).1)
        ∂(densMeas f₀) := by
  have hF2 : Continuous (rieszFieldSmooth s (shearDens f₀ t)) :=
    (regularity_of_smooth_compact hs0 hsd (contDiff_shearDens hsm t)
      (hasCompactSupport_shearDens hc t)).2.2
  have hg : Continuous (fun y : Phase d => packetB hd y.2 (rieszFieldSmooth s (shearDens f₀ t) y.1)) :=
    (continuous_const.clm_apply continuous_snd).clm_apply (hF2.comp continuous_fst)
  have hfc : Continuous (freeFlow (d := d) t) := (shearHomeo t).continuous
  rw [densMeas_shearDens, integral_map hfc.aemeasurable hg.aestronglyMeasurable]

/-- force closeness from `C¹` closeness of the densities, uniformly in the solution. -/
theorem field_close {s : ℝ} (hs0 : 0 < s) (hsd : s < d) {f₀ : Phase d → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hc : HasCompactSupport f₀) (t R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ T : ℝ} (_hT : 0 < T) {f : ℝ → Phase d → ℝ} (_hf : IsSmoothRieszSol s κ f₀ 0 T f)
      (_ht : t ∈ Icc (0 : ℝ) T) {ε : ℝ} (_hfs : ∀ y, f t y ≠ 0 → ‖y‖ ≤ R)
      (_hψs : ∀ y, shearDens f₀ t y ≠ 0 → ‖y‖ ≤ R)
      (_hε : ∀ z, ‖fderiv ℝ (f t) z - fderiv ℝ (shearDens f₀ t) z‖ ≤ ε) {x : Pos d} (_hx : ‖x‖ ≤ R),
      ‖rieszFieldSmooth s (f t) x - rieszFieldSmooth s (shearDens f₀ t) x‖ ≤ ε * K := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, hsd⟩
  refine ⟨volume.real (closedBall (0 : Pos d) R) * (1 + R) ^ ((d : ℝ) + 2) *
      ∫ y in ball (0 : Pos d) (2 * R + 1), |rieszPotential s y|,
    mul_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (integral_nonneg fun y => abs_nonneg _), ?_⟩
  intro κ T hT f hf ht ε hfs hψs hε x hx
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ 0 T f := hf
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) :=
    KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht hf'.smooth
  have hψ := contDiff_shearDens hsm t
  have hφd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f t) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun z => hC t ht z k le_rfl⟩
  have hψd := decay_of_compact hψ (hasCompactSupport_shearDens hc t)
  have hψi : ∀ x, Integrable (fun v => shearDens f₀ t (x, v)) := fun x =>
    integrable_slice hψ.continuous (hasCompactSupport_shearDens hc t) x
  have h := KineticRiesz.Impl.LaneH.RemStab.force_diff_le_of_C1 hs hφ hψ hφd hψd
    (fun x => hf'.density_integrable t ht x) hψi (hf'.force_integrable t ht x)
    (KineticRiesz.Impl.LaneH.G4b.integrable_force_of_decay hs hψ hψd x) hR hfs hψs hε hx
  exact h.trans (le_of_eq (by ring))

end KineticRiesz.Impl.LaneW.Packet

end
