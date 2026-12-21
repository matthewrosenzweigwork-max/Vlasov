module

public import KineticRiesz.Impl.LaneE.X5bPush
public import KineticRiesz.Impl.LaneE.X5bSupp
public import KineticRiesz.Impl.LaneE.SingIBP
public import KineticRiesz.Impl.LaneD.LocalKappaFlow
public import KineticRiesz.Frozen.Shared.IsRieszCharSol

/-!
# B2 / X5b part 2b (route L, PRD-37): a smooth solution is an `IsRieszCharSol`

For `0 ≤ s`, `s + 1 < d`, nonnegative compactly supported `f₀`, a smooth solution `f` (κ = 1) on
`[0,b]` (`0 < b`) with characteristic flow `Φ`:

* `rieszField_marginal_eq`: the Riesz field of the spatial marginal of `pushDensity f₀ Φ t` is
  `rieszFieldSmooth s (f t)` (X5bPush, A's `rieszField_withDensity_eq_conv`, SingIBP).
* `isRieszCharSol_of_smooth`: `IsRieszCharSol s f₀ b Φ`.
* `exists_charFlow`: every smooth solution on `[0,b]` has a characteristic flow (D's `extField`,
  A's global flow).

Reuse (staged, with provenance): H `charFlow_eq_flow`; D `extField_reg`, `extField_of_mem`,
`kinF_bdd`, `charFlow_of_gflow`, `decayAll_spatialDensity`, `contDiff_slice`; A `exists_gflow`,
`lipschitz_of_iteratedFDeriv_one`, `rieszField_withDensity_eq_conv`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5b

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}

theorem lemRange_of {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) :
    (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := by
  rcases hs0.lt_or_eq with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · refine Or.inr ⟨h.symm, ?_⟩
    have : (1 : ℝ) < d := by rw [← h] at hsd; linarith
    exact_mod_cast this

/-- Slice facts for the spatial density of a smooth solution with uniformly bounded support. -/
theorem rho_facts {s : ℝ} {f₀ : Phase d → ℝ} {b : ℝ} {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {R : ℝ}
    (hR : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, 0 ≤ f t z) ∧ ∀ z, f t z ≠ 0 → ‖z‖ ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    ContDiff ℝ ∞ (spatialDensity (f t)) ∧ HasCompactSupport (spatialDensity (f t)) ∧
      ∀ x, 0 ≤ spatialDensity (f t) x := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hsl : ∀ i : Icc (0 : ℝ) b, ContDiff ℝ ∞ (f i) := fun i =>
    LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  refine ⟨(LaneD.SpatialDecay.decayAll_spatialDensity hsl hdec 0).1 ⟨t, ht⟩, ?_,
    fun x => integral_nonneg fun v => (hR t ht).1 _⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have h0 : ∀ v, f t (x, v) = 0 := fun v => by
    by_contra hne
    have h1 := (hR t ht).2 _ hne
    have h2 := norm_fst_le ((x, v) : Phase d)
    linarith
  simp only [spatialDensity, h0, integral_zero]

/-- The spatial marginal of the pushed law is `ρ_t dx`. -/
theorem marginal_eq {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hnn : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, 0 ≤ f t z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    (pushDensity f₀ Φ t).map Prod.fst =
      volume.withDensity fun x => ENNReal.ofReal (spatialDensity (f t) x) := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hc : Continuous (f t) := (LaneD.SpatialDecay.contDiff_slice ht hf'.smooth).continuous
  rw [pushDensity_eq_withDensity_sol hs hb hf hΦ ht]
  exact map_fst_withDensity (hnn t ht) hc.measurable (hf'.density_integrable t ht)

/-- Field identification (κ = 1): the Riesz field of the marginal is `rieszFieldSmooth s (f t)`. -/
theorem rieszField_marginal_eq {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {R : ℝ}
    (hR : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, 0 ≤ f t z) ∧ ∀ z, f t z ≠ 0 → ‖z‖ ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    rieszField s ((pushDensity f₀ Φ t).map Prod.fst) = rieszFieldSmooth s (f t) := by
  obtain ⟨hρ, hρc, hρ0⟩ := rho_facts hf hR ht
  rw [marginal_eq (lemRange_of hs0 hsd) hb hf hΦ (fun u hu => (hR u hu).1) ht,
    SingIBP.rieszFieldSmooth_eq_conv hs0 hsd (hρ.of_le (by exact_mod_cast le_top)) hρc]
  funext x
  exact LaneA.rieszField_withDensity_eq_conv s hρ0 hρ.continuous.measurable x

/-- Every smooth solution on `[0,b]` (`0 < b`) has a characteristic flow. -/
theorem exists_charFlow {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) : ∃ Φ, IsSmoothCharFlow s 1 f 0 b Φ := by
  obtain ⟨hJC, hbd⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf
  have hH := LaneD.LocalKappa.kinF_bdd hJC hbd 1
  obtain ⟨Cs, hCs⟩ := hH.exists_bounds
  obtain ⟨Y, hY⟩ := LaneA.LocalFlow.exists_gflow hH.isJC hCs
  exact ⟨Y, LaneD.LocalKappa.charFlow_of_gflow hJC.continuous
    (fun t ht => LaneD.LocalKappa.extField_of_mem s hb.le f ht) hY⟩


/-- The characteristic ODE in terms of D's clamped field `extField`. -/
theorem charFlow_hasDeriv {s : ℝ} {f : ℝ → Phase d → ℝ} {b : ℝ} (hb : 0 < b)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (z : Phase d) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) b) :
    HasDerivWithinAt (fun r => Φ r z)
      ((Φ u z).2, LaneD.LocalKappa.extField s hb.le f u (Φ u z).1) (Icc 0 b) u := by
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  have h := hΦ'.2 z u hu
  rw [LaneD.LocalKappa.extField_of_mem s hb.le f hu]
  simpa only [one_smul, add_zero] using h

/-- Integral form of a characteristic ODE with a jointly continuous field `F`, for any field `G`
that agrees with `F` on `[0,b]`. -/
theorem flow_integral_of_deriv {b : ℝ} {F G : ℝ → Pos d → Pos d}
    (hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2)) (hGF : ∀ u ∈ Icc (0 : ℝ) b, G u = F u)
    {Φ : ℝ → Phase d → Phase d} (hΦ0 : ∀ z, Φ 0 z = z)
    (hder : ∀ z, ∀ u ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt (fun r => Φ r z) ((Φ u z).2, F u (Φ u z).1) (Icc 0 b) u)
    (z : Phase d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    IntervalIntegrable (fun u => ((Φ u z).2, G u (Φ u z).1)) volume 0 t ∧
      Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, G u (Φ u z).1) := by
  have hΦc : ContinuousOn (fun u => Φ u z) (Icc 0 b) := fun u hu =>
    (hder z u hu).continuousWithinAt
  have hGc : ContinuousOn (fun u => ((Φ u z).2, F u (Φ u z).1)) (Icc 0 b) :=
    (continuous_snd.comp_continuousOn hΦc).prodMk
      (hFc.comp_continuousOn (continuousOn_id.prodMk (continuous_fst.comp_continuousOn hΦc)))
  have hsub : uIcc 0 t ⊆ Icc 0 b := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have heq : EqOn (fun u => ((Φ u z).2, G u (Φ u z).1))
      (fun u => ((Φ u z).2, F u (Φ u z).1)) (uIcc 0 t) := fun u hu => by
    simp only [hGF u (hsub hu)]
  have hFi : IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t :=
    (hGc.mono hsub).intervalIntegrable
  refine ⟨(hGc.mono hsub).intervalIntegrable.congr
    (fun u hu => (heq (uIoc_subset_uIcc hu)).symm), ?_⟩
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hΦc.mono (Icc_subset_Icc le_rfl ht.2)) (fun u hu => ?_) hFi]
  · rw [hΦ0 z]; abel
  · have hu' : u ∈ Icc (0 : ℝ) b := ⟨hu.1.le, hu.2.le.trans ht.2⟩
    exact ((hder z u hu').hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))).hasDerivWithinAt

theorem force_integrable_of {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {R : ℝ}
    (hR : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, 0 ≤ f t z) ∧ ∀ z, f t z ≠ 0 → ‖z‖ ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) (x : Pos d) :
    Integrable (fun y => rieszForce s (x - y)) ((pushDensity f₀ Φ t).map Prod.fst) := by
  obtain ⟨hρ, hρc, hρ0⟩ := rho_facts hf hR ht
  have hd : 1 ≤ d := SingIBP.one_le_d_of hs0 hsd
  rw [marginal_eq (lemRange_of hs0 hsd) hb hf hΦ (fun u hu => (hR u hu).1) ht]
  refine (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp hρ.continuous.measurable :
      Measurable fun y => ENNReal.ofReal (spatialDensity (f t) y))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
  have hce := hρc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous
    (LaneA.locallyIntegrable_rieszForce hd hs0 hsd) x
  refine hce.congr (ae_of_all _ fun y => ?_)
  simp [ENNReal.toReal_ofReal (hρ0 y)]

theorem density_bound_of {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {f₀ : Phase d → ℝ}
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    (hnn : ∀ t ∈ Icc (0 : ℝ) b, ∀ z, 0 ≤ f t z) :
    ∃ R : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) b, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hsl : ∀ i : Icc (0 : ℝ) b, ContDiff ℝ ∞ (f i) := fun i =>
    LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  obtain ⟨C, hC⟩ := (LaneD.SpatialDecay.decayAll_spatialDensity hsl hdec 0).2 0
  refine ⟨C.toNNReal, fun t ht => ?_⟩
  rw [marginal_eq hs hb hf hΦ hnn ht]
  refine Measure.le_iff.2 fun A hA => ?_
  rw [withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  have h := hC ⟨t, ht⟩ x
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

theorem lip_force_of {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {f₀ : Phase d → ℝ} {b : ℝ}
    (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {R : ℝ}
    (hR : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, 0 ≤ f t z) ∧ ∀ z, f t z ≠ 0 → ‖z‖ ≤ R) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) b,
      LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) := by
  obtain ⟨hJC, hbd⟩ := LaneD.LocalKappa.extField_reg (κ := 1) (lemRange_of hs0 hsd) hb hf
  obtain ⟨B, hB⟩ := hbd 1
  refine ⟨B.toNNReal, fun t ht => ?_⟩
  rw [rieszField_marginal_eq hs0 hsd hb hf hΦ hR ht,
    ← LaneD.LocalKappa.extField_of_mem s hb.le f ht]
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (LaneA.LocalFlow.lipschitz_of_iteratedFDeriv_one (hJC.1 t) (hB t) p q).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) (norm_nonneg _))

/-- X5b: a smooth solution (κ = 1) with nonnegative compactly supported data, together with its
characteristic flow, is an `IsRieszCharSol` on `[0,b]`. -/
theorem isRieszCharSol_of_smooth {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z) (hf₀c : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) : IsRieszCharSol s f₀ b Φ := by
  have hs := lemRange_of hs0 hsd
  obtain ⟨R, hR⟩ := sol_nonneg_and_support hs hf₀0 hf₀c hb hf hΦ
  obtain ⟨hJC, -⟩ := LaneD.LocalKappa.extField_reg (κ := 1) hs hb hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  have hGF : ∀ u ∈ Icc (0 : ℝ) b, rieszField s ((pushDensity f₀ Φ u).map Prod.fst) =
      LaneD.LocalKappa.extField s hb.le f u := fun u hu => by
    rw [rieszField_marginal_eq hs0 hsd hb hf hΦ hR hu, LaneD.LocalKappa.extField_of_mem s hb.le f hu]
  have key := fun z {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) =>
    flow_integral_of_deriv hJC.continuous hGF hΦ'.1 (fun z u hu => charFlow_hasDeriv hb hΦ z hu) z ht
  obtain ⟨Y, -, hYc, -, -, -, hΦY⟩ := LaneH.charFlow_eq_flow hs hb le_rfl hb.le hf hΦ
  exact
    { flow_continuous := hYc.continuousOn.congr fun p hp => hΦY p.1 hp.1 p.2
      force_integrable := fun t ht x => force_integrable_of hs0 hsd hb hf hΦ hR ht x
      field_integrable := fun z t ht => (key z ht).1
      flow_eq := fun z t ht => (key z ht).2
      density_bound := density_bound_of hs hb hf hΦ fun u hu => (hR u hu).1
      lip_force := fun _ => lip_force_of hs0 hsd hb hf hΦ hR }

end KineticRiesz.Impl.LaneE.X5b
