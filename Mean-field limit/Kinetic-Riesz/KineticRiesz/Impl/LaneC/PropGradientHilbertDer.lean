module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertDerV
public import KineticRiesz.Impl.LaneC.PropGradientHilbertDerMom
public import KineticRiesz.Impl.LaneC.PropGradientHilbertApp

/-!
# prop:gradient G2 (d), final: clause 3 of eq:hilbert for fixed regime data (source l.2441-2453)

`‖‖H ∇_v A_I‖_ℋ‖_{L⁴_I} ≤ C B` with `B = N^{-1/2} H^{3/2} M^{-(1-x_*)}`:
* `win_hasFDerivAt`: the velocity derivative of one window term is `∫ ξ D_u` (`dvD`, chain rule through the flow);
* `dvG_sm`, `dvG_norm_le`: joint measurability (time clamped to the window) and a uniform bound (`gMaj_bdd`, `dpsi_le`);
* `dvD_centered`, `dvG_centered`: centring, by transport `integral_flowAt_eq` and `∫ f_t = 1`;
* `hilbert_der`: `der_V` gives the `L²(ω_t²)` bound `V`; `cols_sum_sq_sq` gives the fourth moment; final constants.
The internal hypotheses `H ≤ τ₀`, `H ≤ 1`, `0 < e < 1/2` are discharged by the G2 assembly (P52-1, LANES 41).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric Filter KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal Interval Topology

variable {d : ℕ}

/-- The majorant `g` of eq:g is bounded for fixed regime data. -/
theorem gMaj_bdd {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) :
    ∃ Gc : ℝ, ∀ z z' : Phase d, gMaj N δ H α M r₀ z z' ≤ Gc := by
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  refine ⟨H + ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹), fun z z' => ?_⟩
  rw [gMaj_eq_sum N δ H α r₀ hn z z']
  refine add_le_add le_rfl (Finset.sum_le_sum fun m _ => ?_)
  have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hδ : 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := by
    unfold deltaL
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hN _) hH) (Real.rpow_pos_of_pos hL _)
  have ha : 0 ≤ H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) := mul_nonneg hH.le (Real.rpow_nonneg hL.le _)
  have hb : 0 ≤ ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hL.le _) (inv_nonneg.2 hδ.le)
  set δL := deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) with hδL
  have h1 := add_le_add (mul_le_of_le_one_right ha (fastMaj_le_one δL (z.2 - z'.2)))
    (mul_le_of_le_one_right hb (bandMaj_le_one δL (z.2 - z'.2)))
  have h0 := add_nonneg (mul_nonneg ha (fastMaj_nonneg δL (z.2 - z'.2)))
    (mul_nonneg hb (bandMaj_nonneg δL (z.2 - z'.2)))
  exact (mul_le_of_le_one_left h0 (posMaj_le_one _ _)).trans h1

theorem wclamp_mem {a t : ℝ} (hat : a ≤ t) (u : ℝ) : max a (min t u) ∈ Icc a t :=
  ⟨le_max_left _ _, max_le hat (min_le_left _ _)⟩

theorem wclamp_eq {a t u : ℝ} (hu : u ∈ Icc a t) : max a (min t u) = u := by
  rw [min_eq_right hu.2, max_eq_right hu.1]

/-- On the window, the interval integral equals the `Ioc` integral with the time clamped to `[a,t]`. -/
theorem win_eq_wclamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → E}
    {a t : ℝ} (hat : a ≤ t) :
    ∫ u in a..t, G u = ∫ u in Ioc a t, G (max a (min t u)) := by
  rw [intervalIntegral.integral_of_le hat]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [wclamp_eq ⟨hu.1.le, hu.2⟩]

/-- `‖H⁻¹ ∫_a^t G‖ ≤ b` when `‖G‖ ≤ b` on the window and `t − a ≤ H`. -/
theorem win_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → E}
    {a t H b : ℝ} (hH : 0 < H) (hat : a ≤ t) (htH : t - a ≤ H) (hb : 0 ≤ b)
    (hG : ∀ u ∈ Ioc a t, ‖G u‖ ≤ b) : ‖H⁻¹ • ∫ u in a..t, G u‖ ≤ b := by
  have hpt : ∀ u ∈ Ι a t, ‖G u‖ ≤ b := fun u hu => hG u (by rwa [uIoc_of_le hat] at hu)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.2 hat)] at hI
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le)]
  calc H⁻¹ * ‖∫ u in a..t, G u‖ ≤ H⁻¹ * (b * (t - a)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hH.le)
    _ ≤ H⁻¹ * (b * H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htH hb)
        (inv_nonneg.2 hH.le)
    _ = b := by field_simp

/-- `D_u(z, y) = (D₁L♮_u(Z_{u,t} z, Z_{u,t} y) ∘ DZ_{u,t}(z)) ∘ inr` (source l.2441), as in `dpsi_eq`. -/
@[expose] def dvD (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (u t : ℝ) (z y : Phase d) :
    Pos d →L[ℝ] Pos d :=
  ((KD1 K χ r₀ M N δ H α (flowAt Zf u t z) (flowAt Zf u t y) -
      ∫ q, f u q • KD1 K χ r₀ M N δ H α (flowAt Zf u t z) q).comp
    (fderiv ℝ (flowAt Zf u t) z)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Velocity derivative of one window term, identified with `H⁻¹ ∫ ξ D_u` (source l.2441). -/
theorem win_hasFDerivAt (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {ξ : ℝ → ℝ} (hξm : Measurable ξ) (hξ : ∀ u, |ξ u| ≤ 1) {a t : ℝ}
    (hsub : uIcc a t ⊆ Icc (0 : ℝ) T) (z y : Phase d) :
    HasFDerivAt (fun v : Pos d => ∫ u in a..t, ξ u •
        Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t (z.1, v)) (flowAt Zf u t y))
      (∫ u in a..t, ξ u • ((KD1 K χ r₀ M N δ H α (flowAt Zf u t z) (flowAt Zf u t y) -
          ∫ q, f u q • KD1 K χ r₀ M N δ H α (flowAt Zf u t z) q).comp
        (fderiv ℝ (flowAt Zf u t) z)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) z.2 := by
  have hP := psi_param hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α t
  have hE : IsParamC1On (Icc 0 (T : ℝ)) fun (_ : ℝ) (v : Pos d) => ((z.1, v), y) :=
    IsParamC1On.of_contDiff (g := fun v : Pos d => ((z.1, v), y))
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hC := IsParamC1On.comp
    (Γ := fun u (q : Phase d × Phase d) =>
      Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2))
    (Ψ := fun (_ : ℝ) (v : Pos d) => ((z.1, v), y)) hP hE
  have h := hasFDerivAt_integral_smul hC hξm hξ hsub z.2
  refine h.congr_fderiv (intervalIntegral.integral_congr fun u hu => ?_)
  have hu' := hsub hu
  have hΨ := hP.2.1 u hu'
  have h0 : HasFDerivAt (fun q : Phase d × Phase d =>
      Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2))
      (fderiv ℝ (fun q : Phase d × Phase d =>
        Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2)) (z, y)) ((z.1, z.2), y) :=
    (hΨ (z, y)).hasFDerivAt
  have h1' := h0.comp z.2 (hasFDerivAt_vEmb z y z.2)
  have h1 : HasFDerivAt (fun v : Pos d =>
      Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t (z.1, v)) (flowAt Zf u t y))
      ((fderiv ℝ (fun q : Phase d × Phase d =>
        Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2)) (z, y)).comp (vEmb d)) z.2 :=
    h1'
  show ξ u • fderiv ℝ (fun v : Pos d =>
      Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t (z.1, v)) (flowAt Zf u t y)) z.2 = _
  rw [h1.fderiv, dpsi_eq hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α hu' z y]


/-- With the time clamped to the window `[a,t] ⊆ [0,T]`, `D_u(z, y)` is jointly continuous. -/
theorem dvD_clamp_continuous (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T) :
    Continuous fun p : ℝ × (Phase d × Phase d) =>
      dvD K χ r₀ M N δ H α f Zf (max a (min t p.1)) t p.2.1 p.2.2 := by
  have hc := (psi_param hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α t).2.2
  have hm : Continuous fun p : ℝ × (Phase d × Phase d) => (max a (min t p.1), p.2) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  have hmem : ∀ p : ℝ × (Phase d × Phase d),
      (max a (min t p.1), p.2) ∈ Icc 0 (T : ℝ) ×ˢ (univ : Set (Phase d × Phase d)) := fun p =>
    ⟨⟨ha.trans (wclamp_mem hat p.1).1, (wclamp_mem hat p.1).2.trans htT⟩, mem_univ _⟩
  have h1 := (hc.comp_continuous hm hmem).clm_comp
    (continuous_const : Continuous fun _ : ℝ × (Phase d × Phase d) => vEmb d)
  refine h1.congr fun p => ?_
  exact dpsi_eq hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α (hmem p).1 p.2.1 p.2.2

/-- Joint strong measurability of `G(z, y) = H⁻¹ ∫_a^t ξ (H D_u(z, y))`. -/
theorem dvG_sm (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {ξ : ℝ → ℝ} (hξm : Measurable ξ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (htT : t ≤ T) :
    StronglyMeasurable (Function.uncurry fun z y : Phase d =>
      H⁻¹ • ∫ u in a..t, ξ u • (H • dvD K χ r₀ M N δ H α f Zf u t z y)) := by
  have hc := dvD_clamp_continuous hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α ha hat htT
  have hG : StronglyMeasurable (Function.uncurry fun (q : Phase d × Phase d) (u : ℝ) =>
      ξ (max a (min t u)) • (H • dvD K χ r₀ M N δ H α f Zf (max a (min t u)) t q.1 q.2)) := by
    have h1 : Measurable fun p : (Phase d × Phase d) × ℝ => ξ (max a (min t p.2)) :=
      hξm.comp (measurable_const.max (measurable_const.min measurable_snd))
    have h2 : Continuous fun p : (Phase d × Phase d) × ℝ =>
        H • dvD K χ r₀ M N δ H α f Zf (max a (min t p.2)) t p.1.1 p.1.2 :=
      (hc.comp (continuous_snd.prodMk continuous_fst)).const_smul H
    exact h1.stronglyMeasurable.smul h2.stronglyMeasurable
  have hI := (hG.integral_prod_right (ν := volume.restrict (Ioc a t))).const_smul H⁻¹
  have e : (Function.uncurry fun z y : Phase d =>
      H⁻¹ • ∫ u in a..t, ξ u • (H • dvD K χ r₀ M N δ H α f Zf u t z y)) =
      fun q : Phase d × Phase d => H⁻¹ • ∫ u in Ioc a t,
        ξ (max a (min t u)) • (H • dvD K χ r₀ M N δ H α f Zf (max a (min t u)) t q.1 q.2) := by
    funext q
    obtain ⟨z, y⟩ := q
    simp only [Function.uncurry_apply_pair]
    rw [win_eq_wclamp hat]
  rw [e]
  exact hI

/-- Uniform bound on `G` from a uniform bound on `D_u` over the window. -/
theorem dvG_norm_le {χ : Pos d → ℝ} {r₀ M N δ H α : ℝ} {ξ : ℝ → ℝ} (hξ : ∀ u, |ξ u| ≤ 1)
    {a t b : ℝ} (hH : 0 < H) (hat : a ≤ t) (htH : t - a ≤ H) (hb0 : 0 ≤ b)
    (hb : ∀ u ∈ Icc a t, ∀ z y : Phase d, ‖dvD K χ r₀ M N δ H α f Zf u t z y‖ ≤ b) (z y : Phase d) :
    ‖H⁻¹ • ∫ u in a..t, ξ u • (H • dvD K χ r₀ M N δ H α f Zf u t z y)‖ ≤ H * b := by
  refine win_norm_le hH hat htH (mul_nonneg hH.le hb0) fun u hu => ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hH.le]
  calc |ξ u| * (H * ‖dvD K χ r₀ M N δ H α f Zf u t z y‖) ≤ 1 * (H * b) :=
        mul_le_mul (hξ u) (mul_le_mul_of_nonneg_left (hb u ⟨hu.1.le, hu.2⟩ z y) hH.le)
          (by positivity) zero_le_one
    _ = H * b := one_mul _

/-- Centring of `D_u` in the source variable: `∫ D_u(z, y) f_t(y) dy = 0`. -/
theorem dvD_centered (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (z : Phase d) :
    ∫ y, dvD K χ r₀ M N δ H α f Zf u t z y ∂(densAt f t) = 0 := by
  have hc1 : CompleteSpace (Pos d →L[ℝ] Pos d) := ContinuousLinearMap.instCompleteSpace
  have hc2 : CompleteSpace (Phase d →L[ℝ] Pos d) := ContinuousLinearMap.instCompleteSpace
  have := isProbabilityMeasure_densAt hf₀ hf ht
  obtain ⟨B, -, hB⟩ := Ksharp_fderiv_bound hd hs hKreg hK hχ hr₀ hM N δ H α
  have hKD : ∀ p q : Phase d, ‖KD1 K χ r₀ M N δ H α p q‖ ≤ B := fun p q => by
    rw [KD1_eq hχ hKreg hr₀ hM]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := ContinuousLinearMap.norm_inl_le_one ℝ (Phase d) (Phase d)
    have := (hB (p, q)).2
    nlinarith [norm_nonneg (fderiv ℝ (fun q : Phase d × Phase d =>
      Ksharp K χ r₀ M N δ H α q.1 q.2) (p, q))]
  have hfc := (flowAt_regular hd hKreg hs hK hrange hw hf hZ).2.1
  set p₀ := flowAt Zf u t z with hp₀
  have hKc : Continuous fun q => KD1 K χ r₀ M N δ H α p₀ q := by
    have h := (continuous_KD1 hχ hKreg hr₀ hM N δ H α).comp
      (continuous_const.prodMk continuous_id : Continuous fun q : Phase d => (p₀, q))
    exact h.congr fun q => by simp only [Function.comp_apply]
  have hZc : Continuous (flowAt Zf u t) :=
    hfc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hX : Integrable (fun y => KD1 K χ r₀ M N δ H α p₀ (flowAt Zf u t y)) (densAt f t) :=
    Integrable.of_bound (hKc.comp hZc).aestronglyMeasurable B
      (Eventually.of_forall fun y => hKD _ _)
  have hXm : ∫ y, KD1 K χ r₀ M N δ H α p₀ (flowAt Zf u t y) ∂(densAt f t) =
      ∫ q, f u q • KD1 K χ r₀ M N δ H α p₀ q := by
    have hft : Continuous (f t) := (hf.regular t ht).1.continuous
    unfold densAt
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun y => ENNReal.ofReal (f t y))
      (ENNReal.measurable_ofReal.comp hft.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e : ∀ y, (ENNReal.ofReal (f t y)).toReal • KD1 K χ r₀ M N δ H α p₀ (flowAt Zf u t y) =
        f t y • KD1 K χ r₀ M N δ H α p₀ (flowAt Zf u t y) := fun y => by
      rw [ENNReal.toReal_ofReal (hf.nonneg t ht y)]
    simp only [e]
    exact integral_flowAt_eq hd hKreg hs hK hrange hw hf₀ hf hZ hu ht hKc
  let Ψ : (Phase d →L[ℝ] Pos d) →L[ℝ] (Pos d →L[ℝ] Pos d) :=
    ((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip
        (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).comp
      ((ContinuousLinearMap.compL ℝ (Phase d) (Phase d) (Pos d)).flip (fderiv ℝ (flowAt Zf u t) z))
  have e : ∀ y, dvD K χ r₀ M N δ H α f Zf u t z y =
      Ψ (KD1 K χ r₀ M N δ H α p₀ (flowAt Zf u t y) - ∫ q, f u q • KD1 K χ r₀ M N δ H α p₀ q) :=
    fun y => rfl
  have hX' : Integrable (fun y => KD1 K χ r₀ M N δ H α p₀ (flowAt Zf u t y) -
      ∫ q, f u q • KD1 K χ r₀ M N δ H α p₀ q) (densAt f t) := hX.sub (integrable_const _)
  simp only [e]
  rw [Ψ.integral_comp_comm hX', integral_sub hX (integrable_const _), hXm, integral_const]
  simp

/-- Centring of `G(z, ·)` under `f_t`. -/
theorem dvG_centered (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) (hH : 0 ≤ H) {ξ : ℝ → ℝ} (hξm : Measurable ξ) (hξ : ∀ u, |ξ u| ≤ 1) {a t b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ∈ Icc (0 : ℝ) T)
    (hb : ∀ u ∈ Icc a t, ∀ z y : Phase d, ‖dvD K χ r₀ M N δ H α f Zf u t z y‖ ≤ b) (z : Phase d) :
    ∫ y, (H⁻¹ • ∫ u in a..t, ξ u • (H • dvD K χ r₀ M N δ H α f Zf u t z y)) ∂(densAt f t) = 0 := by
  have := isProbabilityMeasure_densAt hf₀ hf ht
  have hc := dvD_clamp_continuous hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α ha hat ht.2
  have e1 : ∀ y, H⁻¹ • ∫ u in a..t, ξ u • (H • dvD K χ r₀ M N δ H α f Zf u t z y) =
      H⁻¹ • ∫ u in Ioc a t, ξ (max a (min t u)) •
        (H • dvD K χ r₀ M N δ H α f Zf (max a (min t u)) t z y) := fun y => by
    rw [win_eq_wclamp hat]
  simp only [e1]
  rw [integral_smul]
  have : IsFiniteMeasure (volume.restrict (Ioc a t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hInt : Integrable (Function.uncurry fun (y : Phase d) (u : ℝ) => ξ (max a (min t u)) •
      (H • dvD K χ r₀ M N δ H α f Zf (max a (min t u)) t z y))
      ((densAt f t).prod (volume.restrict (Ioc a t))) := by
    refine Integrable.of_bound ?_ (H * b) (Eventually.of_forall fun p => ?_)
    · have h1 : Measurable fun p : Phase d × ℝ => ξ (max a (min t p.2)) :=
        hξm.comp (measurable_const.max (measurable_const.min measurable_snd))
      have h2 : Continuous fun p : Phase d × ℝ =>
          H • dvD K χ r₀ M N δ H α f Zf (max a (min t p.2)) t z p.1 :=
        (hc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).const_smul H
      exact (h1.stronglyMeasurable.smul h2.stronglyMeasurable).aestronglyMeasurable
    · show ‖ξ (max a (min t p.2)) • (H • dvD K χ r₀ M N δ H α f Zf (max a (min t p.2)) t z p.1)‖ ≤ H * b
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hH]
      calc |ξ (max a (min t p.2))| * (H * ‖dvD K χ r₀ M N δ H α f Zf (max a (min t p.2)) t z p.1‖)
          ≤ 1 * (H * b) :=
            mul_le_mul (hξ _) (mul_le_mul_of_nonneg_left (hb _ (wclamp_mem hat p.2) z p.1) hH)
              (by positivity) zero_le_one
        _ = H * b := one_mul _
  rw [integral_integral_swap hInt]
  rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_, smul_zero]
  have huc : max a (min t u) = u := wclamp_eq ⟨hu.1.le, hu.2⟩
  simp only [huc]
  rw [integral_smul, integral_smul,
    dvD_centered hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α
      ⟨ha.trans hu.1.le, hu.2.trans ht.2⟩ ht z, smul_zero, smul_zero]


/-- Final constants: `(N−1)^{-4} d⁴ 6|I|² (C_V Q)⁴ ≤ (4 d C_V)⁴ N^{-2} Q⁴`, `Q = H·H^{1/2}M^{x_*−1} = H^{3/2}M^{-(1−x_*)}`. -/
theorem der_num {N card D CV H M x : ℝ} (hN : 2 ≤ N) (hcard0 : 0 ≤ card) (hcard : card ≤ N)
    (hH : 0 < H) :
    ((N - 1)⁻¹) ^ 4 * (D ^ 4 * (6 * card ^ 2 * ((CV * (H * (H ^ (1 / 2 : ℝ) * M ^ (x - 1)))) ^ 2) ^ 2)) ≤
      (4 * (0 + 1) * (D * CV) * (N ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - x)))) ^ 4 := by
  have hN0 : 0 < N := by linarith
  have hH32 : H * H ^ (1 / 2 : ℝ) = H ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH, Real.rpow_one]
  have hMx : M ^ (x - 1) = M ^ (-(1 - x)) := by rw [neg_sub]
  set h : ℝ := H ^ (3 / 2 : ℝ) * M ^ (-(1 - x)) with hh
  have hQ : H * (H ^ (1 / 2 : ℝ) * M ^ (x - 1)) = h := by rw [hh, ← hH32, hMx]; ring
  rw [hQ]
  have e1 : D ^ 4 * (6 * card ^ 2 * ((CV * h) ^ 2) ^ 2) = 6 * card ^ 2 * ((D * CV) ^ 2 * h ^ 2) ^ 2 := by
    ring
  have e2 : (4 * (0 + 1) * (D * CV) * (N ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - x)))) ^ 4 =
      (4 * (0 + 1) * (D * CV)) ^ 4 * (((N ^ (-(1 / 2 : ℝ))) ^ 2) ^ 2 * (h ^ 2) ^ 2) := by
    rw [hh]; ring
  rw [e1, e2, rpow_neg_half_sq hN0]
  exact clause2_num hN hcard0 hcard le_rfl

/-- **G2 (d)**: clause 3 of eq:hilbert for fixed regime data (`H ≤ τ₀`, `H ≤ 1` discharged by the assembly). -/
theorem hilbert_der (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ : ℝ} (hr₀ : 0 < r₀) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (κ K₀ δ H M : ℝ) (N : ℕ), 0 < κ →
      ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ → H ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (I : Finset (Fin N)) (ξ : ℝ → ℝ), Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∫⁻ Z, (∫⁻ z, ‖H • fderiv ℝ (fun v : Pos d => ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, H⁻¹ •
          ∫ u in (max (t - H) 0)..t, ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u)
            (flowAt Zf u t (z.1, v)) (flowAt Zf u t (Z k))) z.2‖ₑ ^ 2 *
          ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
        ENNReal.ofReal ((C * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e)))) ^ 4) := by
  obtain ⟨CV, hCV, τ₀, hτ₀, hV⟩ := der_V hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hαs he he2
  obtain ⟨Cb, C₁, C₂, hCb, hC₁, hC₂, hD⟩ := dpsi_le hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hαs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨4 * (0 + 1) * ((d : ℝ) * CV), by positivity, τ₀, hτ₀,
    fun κ K₀ δ H M N hκ hreg hHτ hH1 t ht I ξ hξm hξ => ?_⟩
  obtain ⟨hN2, -, -, -, -, hNM, hMH, -⟩ := id hreg
  have hN0 : (0 : ℝ) < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hNM
  have hH : 0 < H := hM.trans_le hMH
  have ha : 0 ≤ max (t - H) 0 := le_max_right _ _
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htH : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hsub : uIcc (max (t - H) 0) t ⊆ Icc (0 : ℝ) T := by
    rw [uIcc_of_le hat]; exact Icc_subset_Icc ha ht.2
  have : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hf ht
  obtain ⟨Gc, hGc⟩ := gMaj_bdd (d := d) (δ := δ) (α := alpha d e) (r₀ := r₀) hN0 hH hM
  set b₀ : ℝ := Cb * (C₁ * Gc + C₂ * H) with hb₀
  have hb : ∀ u ∈ Icc (max (t - H) 0) t, ∀ z y : Phase d,
      ‖dvD K χ r₀ M N δ H (alpha d e) f Zf u t z y‖ ≤ b₀ := fun u hu z y => by
    have hu' : u ∈ Icc (0 : ℝ) T := hsub (by rw [uIcc_of_le hat]; exact hu)
    have hut : |u - t| ≤ H := by
      rw [abs_le]; have := le_max_left (t - H) 0; constructor <;> linarith [hu.1, hu.2]
    refine (hD κ K₀ δ N H M hreg hH1 u hu' t ht hut z y).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hGc _ _) hC₁.le) le_rfl) hCb
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans (hb t ⟨hat, le_rfl⟩ 0 0)
  set G : Phase d → Phase d → (Pos d →L[ℝ] Pos d) := fun z y =>
    H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • (H • dvD K χ r₀ M N δ H (alpha d e) f Zf u t z y) with hGdef
  have hGm : StronglyMeasurable (Function.uncurry G) :=
    dvG_sm hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H (alpha d e) hξm ha hat ht.2
  have hGb : ∀ z y, ‖G z y‖ ≤ H * b₀ := fun z y => dvG_norm_le hξ hH hat htH hb0 hb z y
  have hG0 : ∀ z, ∫ y, G z y ∂(densAt f t) = 0 := fun z =>
    dvG_centered hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H (alpha d e) hH.le hξm hξ ha hat ht
      hb z
  -- the derivative of `A_I`
  have hder : ∀ (Z : Config d N) (z : Phase d), H • fderiv ℝ (fun v : Pos d => ((N : ℝ) - 1)⁻¹ •
      ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u)
        (flowAt Zf u t (z.1, v)) (flowAt Zf u t (Z k))) z.2 = ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, G z (Z k) := by
    intro Z z
    have hk : ∀ k ∈ I, HasFDerivAt (fun v : Pos d => H⁻¹ • ∫ u in (max (t - H) 0)..t,
        ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t (z.1, v)) (flowAt Zf u t (Z k)))
        (H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • dvD K χ r₀ M N δ H (alpha d e) f Zf u t z (Z k)) z.2 :=
      fun k _ => (win_hasFDerivAt hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H (alpha d e) hξm hξ
        hsub z (Z k)).const_smul H⁻¹
    have hsum : HasFDerivAt (fun v : Pos d => ((N : ℝ) - 1)⁻¹ •
        ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u)
          (flowAt Zf u t (z.1, v)) (flowAt Zf u t (Z k)))
        (((N : ℝ) - 1)⁻¹ • ∑ k ∈ I,
          H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • dvD K χ r₀ M N δ H (alpha d e) f Zf u t z (Z k)) z.2 :=
      by have h := (HasFDerivAt.fun_sum hk).const_smul (((N : ℝ) - 1)⁻¹); exact h
    rw [hsum.fderiv, smul_comm H, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∫ u in (max (t - H) 0)..t, ξ u • (H • dvD K χ r₀ M N δ H (alpha d e) f Zf u t z (Z k)) =
        H • ∫ u in (max (t - H) 0)..t, ξ u • dvD K χ r₀ M N δ H (alpha d e) f Zf u t z (Z k) := by
      simp_rw [smul_comm (ξ _) H]
      exact intervalIntegral.integral_smul H _
    rw [hGdef]
    dsimp only
    rw [e, smul_comm]
  -- weight facts
  have hωm : Measurable (shearWeight w t) := by
    unfold shearWeight
    exact (hw.2.1.continuous.comp
      ((continuous_fst.sub (continuous_snd.const_smul t)).prodMk continuous_snd)).measurable
  have hω0 : ∀ z, 0 ≤ shearWeight w t z := fun z => (hw.1 _).le
  have hωi : Integrable (shearWeight w t) := by
    have hwint : Integrable w := hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
        nlinarith [hw.1 z, sq_nonneg ‖z.2‖])
    refine ⟨hωm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hω0), lintegral_shearWeight_eq hw t,
      ← ofReal_integral_eq_lintegral_ofReal hwint (Eventually.of_forall fun z => (hw.1 z).le)]
    exact ENNReal.ofReal_lt_top
  set V : ℝ := (CV * (H * (H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1)))) ^ 2 with hVdef
  have hVb : ∀ y, ∫ z, shearWeight w t z * ‖G z y‖ ^ 2 ≤ V := fun y => by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => mul_nonneg (hω0 z) (sq_nonneg _))
      (hωm.aestronglyMeasurable.mul ((sm_fst_slice hGm y).norm.pow 2).aestronglyMeasurable)]
    refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
      (le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hV κ K₀ δ N H M hκ hreg hHτ hH1 t ht ξ hξ y))
    rw [ENNReal.ofReal_mul (hω0 z), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  have hW := cols_sum_sq_sq (densAt f t) volume hω0 hωm hωi hGm hGb hG0 hVb I
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have e1 : ∀ Z : Config d N, (∫⁻ z, ‖H • fderiv ℝ (fun v : Pos d => ((N : ℝ) - 1)⁻¹ •
      ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u)
        (flowAt Zf u t (z.1, v)) (flowAt Zf u t (Z k))) z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ^ 2 =
      ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 4) *
        (∫⁻ z, ‖∑ k ∈ I, G z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ^ 2 := fun Z => by
    have hpt : ∀ z, ‖H • fderiv ℝ (fun v : Pos d => ((N : ℝ) - 1)⁻¹ •
        ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t, ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u)
          (flowAt Zf u t (z.1, v)) (flowAt Zf u t (Z k))) z.2‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z) =
        ENNReal.ofReal ((((N : ℝ) - 1)⁻¹) ^ 2) *
          (‖∑ k ∈ I, G z (Z k)‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) := fun z => by
      rw [hder Z z, enorm_smul, mul_pow, Real.enorm_of_nonneg hc0, ← ENNReal.ofReal_pow hc0, mul_assoc]
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow,
      ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  rw [lintegral_congr e1]
  unfold densAtN
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hW _).trans ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hc0 4)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (I.card : ℝ) ≤ N := by
    have := Finset.card_le_univ I
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  exact der_num hN2 (Nat.cast_nonneg _) hcard hH

end Flow

end KineticRiesz.Impl.LaneC.PropGradientAux
