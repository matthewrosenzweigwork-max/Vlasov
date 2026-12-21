module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.FieldPackage
public import KineticRiesz.Impl.LaneD.SpatialDecay

/-!
# X7g IC.5a, Lagrangian core with a measurable weight

For a smooth solution on `[0,b]` with characteristic flow `Φ`, compactly supported `f₀`, a measurable weight `g` with
`|g| ≤ |f₀|` (for instance `1_H f₀`) and any `C¹` function `Θ` on space-time phase space,
`∫ g Θ(t, Φ_t) = ∫ g Θ(0, ·) + ∫₀ᵗ ∫ g DΘ(u, Φ_u)(1, V_u, E_u(X_u))`.  Same proof as `X7gIC3Lag.lag_ftc` (weight `f₀`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5Lag

open Set MeasureTheory KineticRiesz

variable {d : ℕ}

theorem lag_ftc_w {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀)
    {g : Phase d → ℝ} (hgm : Measurable g) (hg : ∀ z, ‖g z‖ ≤ ‖f₀ z‖)
    {Θ : ℝ × Phase d → ℝ} (hΘ : ContDiff ℝ 1 Θ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    (∫ z, g z * Θ (t, Φ t z) = (∫ z, g z * Θ (0, z)) +
      ∫ u in (0 : ℝ)..t, ∫ z, g z * fderiv ℝ Θ (u, Φ u z)
        (1, ((Φ u z).2, rieszFieldSmooth s (f u) (Φ u z).1))) ∧
    IntervalIntegrable (fun u => ∫ z, g z * fderiv ℝ Θ (u, Φ u z)
        (1, ((Φ u z).2, rieszFieldSmooth s (f u) (Φ u z).1))) volume 0 t := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice
      (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩) hf'.smooth).continuous
    rwa [hf'.initial] at h0
  -- clamped time
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ, ∀ u, P u = (projIcc 0 b hb.le u : ℝ) := ⟨_, fun _ => rfl⟩
  have hPc : Continuous P := by
    rw [show P = fun u => (projIcc 0 b hb.le u : ℝ) from funext hPdef]
    exact continuous_subtype_val.comp continuous_projIcc
  have hPu : ∀ u ∈ Icc (0 : ℝ) b, P u = u := fun u hu => by
    rw [hPdef, projIcc_of_mem _ hu]
  have hPm : ∀ u, P u ∈ Icc (0 : ℝ) b := fun u => by
    rw [hPdef]; exact (projIcc 0 b hb.le u).2
  -- the field, extended
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → Pos d → Pos d, ∀ u x, F u x = rieszFieldSmooth s (f (P u)) x :=
    ⟨_, fun _ _ => rfl⟩
  have hFc : Continuous fun p : ℝ × Pos d => F p.1 p.2 := by
    have h := KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc
      hs hb hf'.smooth hf'.decay 0
    have h2 := (continuous_eval_const (fun _ : Fin 0 => (0 : Pos d))).comp h
    refine h2.congr fun p => ?_
    rw [Function.comp_apply, iteratedFDeriv_zero_apply, hFdef, hPdef]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ u x, ‖F u x‖ ≤ B := by
    have hsl : ∀ i : Icc (0 : ℝ) b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i =>
      KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
    have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
      obtain ⟨C, hC⟩ := hf'.decay k L
      exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
    obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth
      hs hsl hdec 0
    refine ⟨B, fun u x => ?_⟩
    have := hB (projIcc 0 b hb.le u) x
    rwa [norm_iteratedFDeriv_zero, ← hPdef, ← hFdef] at this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  -- the flow, extended
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ → Phase d → Phase d, ∀ u z, Z u z = Y (P u) z := ⟨_, fun _ _ => rfl⟩
  have hZc : Continuous fun p : ℝ × Phase d => Z p.1 p.2 := by
    simp only [hZdef]
    exact hYc.comp ((hPc.comp continuous_fst).prodMk continuous_snd)
  have hZx : ∀ x ∈ Icc (0 : ℝ) b, ∀ z, Z x z = Φ x z := fun x hx z => by
    rw [hZdef, hPu x hx, hΦY x hx]
  -- compact set of the clamped trajectories of the support
  have hK : IsCompact ((fun p : ℝ × Phase d => (P p.1, Z p.1 p.2)) ''
      (Icc (0 : ℝ) b ×ˢ tsupport f₀)) :=
    (isCompact_Icc.prod hc₀).image ((hPc.comp continuous_fst).prodMk hZc)
  obtain ⟨CD, hCD⟩ : ∃ CD : ℝ, ∀ p ∈ (fun p : ℝ × Phase d => (P p.1, Z p.1 p.2)) ''
      (Icc (0 : ℝ) b ×ˢ tsupport f₀), ‖fderiv ℝ Θ p‖ ≤ CD :=
    hK.exists_bound_of_continuousOn (hΘ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u z, z ∈ tsupport f₀ → ‖Z u z‖ ≤ M := by
    have hK' : IsCompact (Icc (0 : ℝ) b ×ˢ tsupport f₀) := isCompact_Icc.prod hc₀
    obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (hYc.continuousOn)
    refine ⟨M, fun u z hz => ?_⟩
    rw [hZdef]
    exact hM (P u, z) ⟨hPm u, hz⟩
  -- the integrand
  obtain ⟨Gc, hGcdef⟩ : ∃ Gc : ℝ → Phase d → ℝ, ∀ u z, Gc u z =
      fderiv ℝ Θ (P u, Z u z) (1, ((Z u z).2, F u (Z u z).1)) := ⟨_, fun _ _ => rfl⟩
  have hGcc : Continuous fun p : ℝ × Phase d => Gc p.1 p.2 := by
    simp only [hGcdef]
    have h1 : Continuous fun p : ℝ × Phase d => fderiv ℝ Θ (P p.1, Z p.1 p.2) :=
      (hΘ.continuous_fderiv one_ne_zero).comp ((hPc.comp continuous_fst).prodMk hZc)
    have h2 : Continuous fun p : ℝ × Phase d =>
        ((1 : ℝ), ((Z p.1 p.2).2, F p.1 (Z p.1 p.2).1)) :=
      continuous_const.prodMk (hZc.snd.prodMk (hFc.comp (continuous_fst.prodMk hZc.fst)))
    exact h1.clm_apply h2
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → Phase d → ℝ, ∀ u z, G u z = g z * Gc u z := ⟨_, fun _ _ => rfl⟩
  have hGm : Measurable fun p : ℝ × Phase d => G p.1 p.2 := by
    simp only [hGdef]
    exact (hgm.comp measurable_snd).mul hGcc.measurable
  have hGb : ∀ u z, ‖G u z‖ ≤ (CD * (1 + M + B)) * ‖f₀ z‖ := fun u z => by
    by_cases hz : z ∈ tsupport f₀
    · have hu : (P u, Z u z) ∈ (fun p : ℝ × Phase d => (P p.1, Z p.1 p.2)) ''
          (Icc (0 : ℝ) b ×ˢ tsupport f₀) := ⟨(P u, z), ⟨hPm u, hz⟩, by
        show (P (P u), Z (P u) z) = (P u, Z u z)
        rw [hZdef (P u) z, hZdef u z, hPu (P u) (hPm u)]⟩
      have hCD0 : 0 ≤ CD := (norm_nonneg _).trans (hCD _ hu)
      have hMz : ‖Z u z‖ ≤ M := hM u z hz
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hMz
      have hV : ‖(Z u z).2‖ ≤ M := (norm_snd_le _).trans hMz
      have hvec : ‖((1 : ℝ), ((Z u z).2, F u (Z u z).1))‖ ≤ 1 + M + B := by
        simp only [Prod.norm_def, norm_one]
        refine max_le (by linarith) (max_le (by linarith) ?_)
        linarith [hB u (Z u z).1]
      have h1 : ‖Gc u z‖ ≤ CD * (1 + M + B) := by
        rw [hGcdef]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hCD _ hu) hvec (norm_nonneg _) hCD0)
      rw [hGdef, norm_mul, mul_comm (CD * (1 + M + B))]
      exact mul_le_mul (hg z) h1 (norm_nonneg _) (norm_nonneg _)
    · have h0 : f₀ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have h1 : ‖g z‖ ≤ 0 := by simpa [h0] using hg z
      have h2 : g z = 0 := norm_le_zero_iff.1 h1
      simp [hGdef, h2, h0]
  have hGi : Integrable (Function.uncurry G) ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
    have hbd : Integrable (fun p : ℝ × Phase d => (1 : ℝ) * ((CD * (1 + M + B)) * ‖f₀ p.2‖))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod
        ((hf0c.integrable_of_hasCompactSupport hc₀).norm.const_mul _)
    refine hbd.mono' hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have := hGb p.1 p.2
    simpa [Function.uncurry] using this
  -- pointwise fundamental theorem of calculus
  have hftc : ∀ z, g z * Θ (t, Φ t z) = g z * Θ (0, z) + ∫ u in (0 : ℝ)..t, G u z := fun z => by
    have hcont : ContinuousOn (fun u => g z * Θ (u, Z u z)) (Icc 0 t) :=
      (continuous_const.mul (hΘ.continuous.comp
        (continuous_id.prodMk (hZc.comp (continuous_id.prodMk continuous_const))))).continuousOn
    have hder : ∀ x ∈ Ioo (0 : ℝ) t,
        HasDerivWithinAt (fun u => g z * Θ (u, Z u z)) (G x z) (Ioi x) x := fun x hx => by
      have hxb : x ∈ Icc (0 : ℝ) b := ⟨hx.1.le, hx.2.le.trans ht.2⟩
      have hnhds : Icc (0 : ℝ) b ∈ nhds x := Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)
      have h1 := (hΦ'.2 z x hxb).hasDerivAt hnhds
      have heq : (fun u => Z u z) =ᶠ[nhds x] fun u => Φ u z := by
        filter_upwards [hnhds] with u hu
        exact hZx u hu z
      have h2 := h1.congr_of_eventuallyEq heq
      simp only [one_smul, add_zero] at h2
      have h3 : HasDerivAt (fun u => (u, Z u z))
          ((1 : ℝ), ((Φ x z).2, rieszFieldSmooth s (f x) (Φ x z).1)) x :=
        (hasDerivAt_id' x).prodMk h2
      have hΘd : HasFDerivAt Θ (fderiv ℝ Θ (x, Z x z)) (x, Z x z) :=
        (hΘ.differentiable one_ne_zero _).hasFDerivAt
      have h4 := hΘd.comp_hasDerivAt x h3
      have h5 := (h4.const_mul (g z)).hasDerivWithinAt (s := Ioi x)
      have hGx : G x z = g z * fderiv ℝ Θ (x, Z x z)
          ((1 : ℝ), ((Φ x z).2, rieszFieldSmooth s (f x) (Φ x z).1)) := by
        rw [hGdef, hGcdef, hPu x hxb, hFdef, hPu x hxb, hZx x hxb z]
      rw [hGx]
      exact h5
    have hint : IntervalIntegrable (fun u => G u z) volume 0 t := by
      have hc : Continuous fun u : ℝ => G u z := by
        simp only [hGdef]
        exact continuous_const.mul (hGcc.comp (continuous_id.prodMk continuous_const))
      exact hc.intervalIntegrable _ _
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hder hint
    rw [this]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
    simp only [hZx t ht z, hZx 0 h0 z, hΦ'.1 z]
    ring
  have hA : Integrable (fun z : Phase d => g z * Θ (0, z)) := by
    have hA0 : Integrable (fun z : Phase d => f₀ z * Θ (0, z)) :=
      (hf0c.mul (hΘ.continuous.comp (continuous_const.prodMk continuous_id))
        ).integrable_of_hasCompactSupport hc₀.mul_right
    refine hA0.norm.mono' ((hgm.mul (hΘ.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      ).aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hg z) (norm_nonneg _)
  have hBi : Integrable (fun z => ∫ u in (0 : ℝ)..t, G u z) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    exact hGi.integral_prod_right
  have hIoc : EqOn (fun u => ∫ z, G u z)
      (fun u => ∫ z, g z * fderiv ℝ Θ (u, Φ u z)
        (1, ((Φ u z).2, rieszFieldSmooth s (f u) (Φ u z).1))) (Ioc 0 t) :=
    fun u hu => by
      have hub : u ∈ Icc (0 : ℝ) b := ⟨hu.1.le, hu.2.trans ht.2⟩
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hGdef, hGcdef, hFdef, hZdef, hPu u hub, hΦY u hub]
  refine ⟨?_, ?_⟩
  · simp_rw [hftc]
    rw [integral_add hA hBi]
    congr 1
    simp only [intervalIntegral.integral_of_le ht.1]
    rw [integral_integral_swap (f := fun z u => G u z) hGi.swap]
    exact setIntegral_congr_fun measurableSet_Ioc hIoc
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact IntegrableOn.congr_fun hGi.integral_prod_left hIoc measurableSet_Ioc

end KineticRiesz.Impl.LaneI.X7gIC5Lag
