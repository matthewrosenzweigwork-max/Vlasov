module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.FieldPackage

/-!
# X7g node GP.3, step (c1): pair integrals along the flow (source l.8783)

"One can first cut off `g_s` smoothly inside radius `r` and differentiate the pair integral in initial
coordinates." For a smooth solution on `[0,b]` with characteristic flow `Φ = (X, V)` (κ = 1), compactly
supported `f₀` and any `C¹` kernel `k`, the pair integral `∬ k(X_t z - X_t z') f₀(z) f₀(z')` satisfies the
integrated form of `d/dt = ∬ Dk(X_t z - X_t z')(V_t z - V_t z') f₀ f₀`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

variable {d : ℕ}

/-- **GP.3c, first step (pair integral along the flow, smooth kernel).** For a `C¹` kernel `k`,
`∬ k(X_t z - X_t z') f₀ f₀ = ∬ k(x - x') f₀ f₀ + ∫₀ᵗ ∬ Dk(X_u z - X_u z')(V_u z - V_u z') f₀ f₀ du`
(l.8783: "cut off `g_s` smoothly inside radius `r` and differentiate the pair integral in initial
coordinates"; `k` is the cut-off kernel). -/
theorem pair_lagrange {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {k : Pos d → ℝ}
    (hk : ContDiff ℝ 1 k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) :
    (∫ q : Phase d × Phase d, k ((Φ t q.1).1 - (Φ t q.2).1) * (f₀ q.1 * f₀ q.2) =
      (∫ q : Phase d × Phase d, k (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) +
      ∫ u in (0 : ℝ)..t, ∫ q : Phase d × Phase d,
        fderiv ℝ k ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2)) ∧
    IntervalIntegrable (fun u => ∫ q : Phase d × Phase d,
        fderiv ℝ k ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2))
      volume 0 t := by
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) f 0 b Φ := hΦ
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hf0c : Continuous f₀ := by
    have h0 := (LaneD.SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl, hb.le⟩)
      hf'.smooth).continuous
    rwa [hf'.initial] at h0
  have hf0i : Integrable f₀ := hf0c.integrable_of_hasCompactSupport hc₀
  have hq : Integrable (fun q : Phase d × Phase d => ‖f₀ q.1‖ * ‖f₀ q.2‖) := by
    rw [Measure.volume_eq_prod]
    exact hf0i.norm.mul_prod hf0i.norm
  have hzero : ∀ q : Phase d × Phase d, q ∉ tsupport f₀ ×ˢ tsupport f₀ → f₀ q.1 * f₀ q.2 = 0 :=
    fun q hq' => by
      rcases not_and_or.1 hq' with h | h
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  have hff : Continuous fun q : Phase d × Phase d => f₀ q.1 * f₀ q.2 :=
    (hf0c.comp continuous_fst).mul (hf0c.comp continuous_snd)
  -- the time variable, clamped to `[0,b]`
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ, ∀ u, P u = (projIcc 0 b hb.le u : ℝ) := ⟨_, fun _ => rfl⟩
  have hPc : Continuous P := by
    rw [show P = fun u => (projIcc 0 b hb.le u : ℝ) from funext hPdef]
    exact continuous_subtype_val.comp continuous_projIcc
  have hPu : ∀ u ∈ Icc (0 : ℝ) b, P u = u := fun u hu => by
    rw [hPdef, projIcc_of_mem _ hu]
  have hPI : ∀ u, P u ∈ Icc (0 : ℝ) b := fun u => by rw [hPdef]; exact (projIcc 0 b hb.le u).2
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ → Phase d → Phase d, ∀ u z, Z u z = Y (P u) z := ⟨_, fun _ _ => rfl⟩
  have hZc : Continuous fun p : ℝ × Phase d => Z p.1 p.2 := by
    simp only [hZdef]
    exact hYc.comp ((hPc.comp continuous_fst).prodMk continuous_snd)
  have hZ2 : ∀ i : Phase d × Phase d → Phase d, Continuous i →
      Continuous fun p : ℝ × (Phase d × Phase d) => Z p.1 (i p.2) := fun i hi =>
    hZc.comp (continuous_fst.prodMk (hi.comp continuous_snd))
  -- the integrand
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → Phase d × Phase d → ℝ, ∀ u q, G u q =
      fderiv ℝ k ((Z u q.1).1 - (Z u q.2).1) ((Z u q.1).2 - (Z u q.2).2) * (f₀ q.1 * f₀ q.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ × (Phase d × Phase d) → ℝ, ∀ p, J p =
      fderiv ℝ k ((Z p.1 p.2.1).1 - (Z p.1 p.2.2).1) ((Z p.1 p.2.1).2 - (Z p.1 p.2.2).2) :=
    ⟨_, fun _ => rfl⟩
  have hJc : Continuous J := by
    simp only [show J = fun p : ℝ × (Phase d × Phase d) =>
      fderiv ℝ k ((Z p.1 p.2.1).1 - (Z p.1 p.2.2).1) ((Z p.1 p.2.1).2 - (Z p.1 p.2.2).2) from funext hJdef]
    have h1 := hZ2 Prod.fst continuous_fst
    have h2 := hZ2 Prod.snd continuous_snd
    exact ((hk.continuous_fderiv one_ne_zero).comp (h1.fst.sub h2.fst)).clm_apply (h1.snd.sub h2.snd)
  have hGc : Continuous fun p : ℝ × (Phase d × Phase d) => G p.1 p.2 := by
    simp only [hGdef, ← hJdef]
    exact hJc.mul (hff.comp continuous_snd)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u q, q ∈ tsupport f₀ ×ˢ tsupport f₀ → ‖J (u, q)‖ ≤ M := by
    have hK : IsCompact (Icc (0 : ℝ) b ×ˢ (tsupport f₀ ×ˢ tsupport f₀)) :=
      isCompact_Icc.prod (hc₀.prod hc₀)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJc.continuousOn
    refine ⟨M, fun u q hq' => ?_⟩
    have hJP : J (u, q) = J (P u, q) := by
      rw [hJdef, hJdef]
      simp only [hZdef, hPdef, projIcc_val]
    rw [hJP]
    exact hM (P u, q) ⟨hPI u, hq'⟩
  have hGb : ∀ u q, ‖G u q‖ ≤ max M 0 * (‖f₀ q.1‖ * ‖f₀ q.2‖) := fun u q => by
    by_cases hqS : q ∈ tsupport f₀ ×ˢ tsupport f₀
    · rw [hGdef, ← hJdef (u, q), norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM u q hqS).trans (le_max_left _ _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [hGdef, hzero q hqS, mul_zero, norm_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume : Measure (Phase d × Phase d))) := by
    have hbd : Integrable (fun p : ℝ × (Phase d × Phase d) =>
        (1 : ℝ) * (max M 0 * (‖f₀ p.2.1‖ * ‖f₀ p.2.2‖)))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume : Measure (Phase d × Phase d))) :=
      (integrable_const (1 : ℝ)).mul_prod (hq.const_mul _)
    refine hbd.mono' hGc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have := hGb p.1 p.2
    simpa [Function.uncurry] using this
  -- integrability of the initial pair integrand
  have hA : Integrable fun q : Phase d × Phase d => k (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) := by
    have hkc : Continuous fun q : Phase d × Phase d => k (q.1.1 - q.2.1) :=
      hk.continuous.comp (continuous_fst.fst.sub continuous_snd.fst)
    obtain ⟨M0, hM0⟩ := (hc₀.prod hc₀).exists_bound_of_continuousOn hkc.continuousOn
    refine (hq.const_mul (max M0 0)).mono' (hkc.mul hff).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    by_cases hqS : q ∈ tsupport f₀ ×ˢ tsupport f₀
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM0 q hqS).trans (le_max_left _ _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [hzero q hqS, mul_zero, norm_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- pointwise fundamental theorem of calculus
  have hZΦ : ∀ u ∈ Icc (0 : ℝ) b, ∀ z, Z u z = Φ u z := fun u hu z => by
    rw [hZdef, hPu u hu, hΦY u hu]
  have hftc : ∀ q : Phase d × Phase d, k ((Φ t q.1).1 - (Φ t q.2).1) * (f₀ q.1 * f₀ q.2) =
      k (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) + ∫ u in (0 : ℝ)..t, G u q := fun q => by
    have hcont : ContinuousOn (fun u => k ((Z u q.1).1 - (Z u q.2).1) * (f₀ q.1 * f₀ q.2)) (Icc 0 t) := by
      have h1 := hZc.comp (continuous_id.prodMk (continuous_const (y := q.1)))
      have h2 := hZc.comp (continuous_id.prodMk (continuous_const (y := q.2)))
      exact ((hk.continuous.comp (h1.fst.sub h2.fst)).mul continuous_const).continuousOn
    have hder : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivWithinAt
        (fun u => k ((Z u q.1).1 - (Z u q.2).1) * (f₀ q.1 * f₀ q.2)) (G x q) (Ioi x) x := fun x hx => by
      have hxb : x ∈ Icc (0 : ℝ) b := ⟨hx.1.le, hx.2.le.trans ht.2⟩
      have hnhds : Icc (0 : ℝ) b ∈ nhds x := Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)
      have hX : ∀ z, HasDerivAt (fun u => (Z u z).1) (Φ x z).2 x := fun z => by
        have h1 := (hΦ'.2 z x hxb).hasDerivAt hnhds
        have heq : (fun u => Z u z) =ᶠ[nhds x] fun u => Φ u z := by
          filter_upwards [hnhds] with u hu
          exact hZΦ u hu z
        exact (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivAt x
          (h1.congr_of_eventuallyEq heq)
      have hD := ((hk.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x
        ((hX q.1).sub (hX q.2))).mul_const (f₀ q.1 * f₀ q.2)
      convert hD.hasDerivWithinAt (s := Ioi x) using 1
      · rfl
      · rw [hGdef, hZΦ x hxb, hZΦ x hxb, Pi.sub_apply, hZΦ x hxb, hZΦ x hxb]
    have hint : IntervalIntegrable (fun u => G u q) volume 0 t :=
      (hGc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hder hint,
      hZΦ t ht, hZΦ t ht, hZΦ 0 ⟨le_rfl, hb.le⟩, hZΦ 0 ⟨le_rfl, hb.le⟩, hΦ'.1, hΦ'.1]
    ring
  have hBi : Integrable (fun q : Phase d × Phase d => ∫ u in (0 : ℝ)..t, G u q) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    exact hGi.integral_prod_right
  have hIoc : EqOn (fun u => ∫ q : Phase d × Phase d, G u q)
      (fun u => ∫ q : Phase d × Phase d,
        fderiv ℝ k ((Φ u q.1).1 - (Φ u q.2).1) ((Φ u q.1).2 - (Φ u q.2).2) * (f₀ q.1 * f₀ q.2))
      (Ioc 0 t) := fun u hu => by
    have hub : u ∈ Icc (0 : ℝ) b := ⟨hu.1.le, hu.2.trans ht.2⟩
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hGdef, hZΦ u hub]
  refine ⟨?_, ?_⟩
  · simp_rw [hftc]
    rw [integral_add hA hBi]
    congr 1
    simp only [intervalIntegral.integral_of_le ht.1]
    rw [integral_integral_swap (f := fun q u => G u q) hGi.swap]
    exact setIntegral_congr_fun measurableSet_Ioc hIoc
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact IntegrableOn.congr_fun hGi.integral_prod_left hIoc measurableSet_Ioc

end KineticRiesz.Impl.LaneD.X7g
