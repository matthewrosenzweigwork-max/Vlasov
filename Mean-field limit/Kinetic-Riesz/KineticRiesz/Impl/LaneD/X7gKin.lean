module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.FieldPackage

/-!
# X7g node GP.3, second step: the kinetic energy along the flow (source l.8776-8783)

For a smooth solution on `[0,b]` with characteristic flow `Φ = (X, V)` (κ = 1) and compactly supported `f₀`,
`∫ |V_t|² f₀ = ∫ |v|² f₀ + ∫₀ᵗ ∫ 2 V_u · E_u(X_u) f₀ du` ("differentiate ... in initial coordinates", l.8783).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

variable {d : ℕ}

/-- **GP.3b (kinetic part, integrated form)**, with the integrability of the time integrand. -/
theorem kinetic_lagrange {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) :
    (∫ z, ‖(Φ t z).2‖ ^ 2 * f₀ z = (∫ z, ‖z.2‖ ^ 2 * f₀ z) +
      ∫ u in (0 : ℝ)..t, ∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z) ∧
    IntervalIntegrable (fun u => ∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z)
      volume 0 t := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  -- continuity of `f₀`
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  -- the field, extended by `projIcc`
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ, ∀ u, P u = (projIcc 0 b hb.le u : ℝ) := ⟨_, fun _ => rfl⟩
  have hPc : Continuous P := by
    rw [show P = fun u => (projIcc 0 b hb.le u : ℝ) from funext hPdef]
    exact continuous_subtype_val.comp continuous_projIcc
  have hPu : ∀ u ∈ Icc (0 : ℝ) b, P u = u := fun u hu => by
    rw [hPdef, projIcc_of_mem _ hu]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → Pos d → Pos d, ∀ u x, F u x = rieszFieldSmooth s (f (P u)) x :=
    ⟨_, fun _ _ => rfl⟩
  have hFc : Continuous fun p : ℝ × Pos d => F p.1 p.2 := by
    have h := LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hb hf'.smooth
      hf'.decay 0
    have h2 := (continuous_eval_const (fun _ : Fin 0 => (0 : Pos d))).comp h
    refine h2.congr fun p => ?_
    rw [Function.comp_apply, iteratedFDeriv_zero_apply, hFdef, hPdef]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ u x, ‖F u x‖ ≤ B := by
    have hsl : ∀ i : Icc (0 : ℝ) b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i =>
      LaneD.SpatialDecay.contDiff_slice i.2 hf'.smooth
    have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc (0 : ℝ) b) z,
        ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
      obtain ⟨C, hC⟩ := hf'.decay k L
      exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
    obtain ⟨B, hB⟩ := LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth hs hsl hdec 0
    refine ⟨B, fun u x => ?_⟩
    have := hB (projIcc 0 b hb.le u) x
    rwa [norm_iteratedFDeriv_zero, ← hPdef, ← hFdef] at this
  -- the flow, extended by `projIcc`
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ → Phase d → Phase d, ∀ u z, Z u z = Y (P u) z := ⟨_, fun _ _ => rfl⟩
  have hZc : Continuous fun p : ℝ × Phase d => Z p.1 p.2 := by
    simp only [hZdef]
    exact hYc.comp ((hPc.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u z, z ∈ tsupport f₀ → ‖Z u z‖ ≤ M := by
    have hK : IsCompact (Icc (0 : ℝ) b ×ˢ tsupport f₀) := isCompact_Icc.prod hc₀
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hYc.continuousOn)
    refine ⟨M, fun u z hz => ?_⟩
    rw [hZdef]
    exact hM (P u, z) ⟨by rw [hPdef]; exact (projIcc 0 b hb.le u).2, hz⟩
  -- the integrand
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → Phase d → ℝ, ∀ u z, G u z = 2 * inner ℝ (Z u z).2 (F u (Z u z).1) * f₀ z :=
    ⟨_, fun _ _ => rfl⟩
  have hGc : Continuous fun p : ℝ × Phase d => G p.1 p.2 := by
    simp only [hGdef]
    have h1 : Continuous fun p : ℝ × Phase d => (Z p.1 p.2).2 := hZc.snd
    have h2 : Continuous fun p : ℝ × Phase d => F p.1 (Z p.1 p.2).1 :=
      hFc.comp (continuous_fst.prodMk hZc.fst)
    exact (continuous_const.mul (h1.inner h2)).mul (hf0c.comp continuous_snd)
  have hGb : ∀ u z, ‖G u z‖ ≤ 2 * (M * B) * ‖f₀ z‖ := fun u z => by
    by_cases hz : z ∈ tsupport f₀
    · have hMz := hM u z hz
      have hV : ‖(Z u z).2‖ ≤ M := (norm_snd_le _).trans hMz
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB u 0)
      rw [hGdef]
      simp only [norm_mul, Real.norm_ofNat]
      have hi := norm_inner_le_norm (𝕜 := ℝ) (Z u z).2 (F u (Z u z).1)
      have := mul_le_mul hV (hB u (Z u z).1) (norm_nonneg _) ((norm_nonneg _).trans hV)
      gcongr
      exact hi.trans this
    · have : f₀ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hGdef, this]
  -- integrability on the product
  have hGi : Integrable (Function.uncurry G) ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
    have hbd : Integrable (fun p : ℝ × Phase d => (1 : ℝ) * (2 * (M * B) * ‖f₀ p.2‖))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod
        ((hf0c.integrable_of_hasCompactSupport hc₀).norm.const_mul _)
    refine hbd.mono' hGc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have := hGb p.1 p.2
    simpa [Function.uncurry] using this
  -- pointwise fundamental theorem of calculus
  have hftc : ∀ z, ‖(Φ t z).2‖ ^ 2 * f₀ z = ‖z.2‖ ^ 2 * f₀ z + ∫ u in (0 : ℝ)..t, G u z := fun z => by
    have hcont : ContinuousOn (fun u => ‖(Z u z).2‖ ^ 2 * f₀ z) (Icc 0 t) :=
      (((hZc.comp (continuous_id.prodMk continuous_const)).snd.norm.pow 2).mul
        continuous_const).continuousOn
    have hder : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivWithinAt (fun u => ‖(Z u z).2‖ ^ 2 * f₀ z) (G x z) (Ioi x) x :=
      fun x hx => by
        have hxb : x ∈ Icc (0 : ℝ) b := ⟨hx.1.le, hx.2.le.trans ht.2⟩
        have hnhds : Icc (0 : ℝ) b ∈ nhds x := Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)
        have h1 := (hΦ'.2 z x hxb).hasDerivAt hnhds
        have heq : (fun u => Z u z) =ᶠ[nhds x] fun u => Φ u z := by
          filter_upwards [hnhds] with u hu
          simp only [hZdef, hPu u hu, hΦY u hu]
        have h2 : HasDerivAt (fun u => Z u z) _ x := h1.congr_of_eventuallyEq heq
        have h3 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivAt x h2).norm_sq
        have h4 := (h3.mul_const (f₀ z)).hasDerivWithinAt (s := Ioi x)
        convert h4 using 1
        · rfl
        · rw [hGdef, hFdef, hZdef, hPu x hxb, ← hΦY x hxb]
          simp only [Function.comp_apply, hZdef, hPu x hxb, ← hΦY x hxb,
            one_smul, add_zero]
          rfl
    have hint : IntervalIntegrable (fun u => G u z) volume 0 t :=
      (hGc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hder hint
    rw [this]
    simp only [hZdef, hPu t ht, hPu 0 ⟨le_rfl, hb.le⟩, ← hΦY t ht, ← hΦY 0 ⟨le_rfl, hb.le⟩, hΦ'.1 z]
    ring
  have hA : Integrable (fun z : Phase d => ‖z.2‖ ^ 2 * f₀ z) :=
    ((continuous_snd.norm.pow 2).mul hf0c).integrable_of_hasCompactSupport hc₀.mul_left
  have hBi : Integrable (fun z => ∫ u in (0 : ℝ)..t, G u z) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    exact hGi.integral_prod_right
  have hIoc : EqOn (fun u => ∫ z, G u z)
      (fun u => ∫ z, 2 * inner ℝ (Φ u z).2 (rieszFieldSmooth s (f u) (Φ u z).1) * f₀ z) (Ioc 0 t) :=
    fun u hu => by
      have hub : u ∈ Icc (0 : ℝ) b := ⟨hu.1.le, hu.2.trans ht.2⟩
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hGdef, hFdef, hZdef, hPu u hub, hΦY u hub]
  refine ⟨?_, ?_⟩
  · simp_rw [hftc]
    rw [integral_add hA hBi]
    congr 1
    simp only [intervalIntegral.integral_of_le ht.1]
    rw [integral_integral_swap (f := fun z u => G u z) hGi.swap]
    exact setIntegral_congr_fun measurableSet_Ioc hIoc
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact IntegrableOn.congr_fun hGi.integral_prod_left hIoc measurableSet_Ioc

end KineticRiesz.Impl.LaneD.X7g
