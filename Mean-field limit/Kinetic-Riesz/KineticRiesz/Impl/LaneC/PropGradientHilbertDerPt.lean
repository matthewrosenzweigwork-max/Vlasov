module

public import KineticRiesz.Impl.LaneC.ShiftsUDDer
public import KineticRiesz.Impl.LaneC.LemFieldderShiftDiff

/-!
# prop:gradient G2 (d), part 2: the velocity derivative of the window field, pointwise (source l.2441-2445)

* `hasFDerivAt_integral_smul`: differentiation under `∫_a^b ξ(w) Ψ_w dw` for an `IsParamC1On` family and a measurable
  `|ξ| ≤ 1` (dominated convergence; `ξ` need not be continuous).
* `psi_param`: `(w, (z, y)) ↦ L♮_w(Z_{w,t} z, Z_{w,t} y)` is `IsParamC1On [0,T]`.
* `dpsi_eq`: its derivative along `v ↦ ((x, v), y)` is `(D₁L♮_w(Z z, Z y) ∘ DZ_{w,t}(z)) ∘ inr`,
  `D₁L♮ = KD1 − ∫ f_w KD1`.
* `dpsi_le`: for `|w − t| ≤ H ≤ 1`, its norm is `≤ Cb (C₁ g(Z z, Z y) + C₂ H)` (chain-rule block bound, l.1966-1968;
  the majorant `g` of eq:g, l.1876-1880; the mean, `mean_blk_le`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric Filter KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal Interval Topology

variable {d : ℕ}

section Generic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Differentiation under the time integral with a measurable bounded weight. -/
theorem hasFDerivAt_integral_smul [FiniteDimensional ℝ E] {S : Set ℝ} {Ψ : ℝ → E → F}
    (h : IsParamC1On S Ψ) {ξ : ℝ → ℝ} (hξm : Measurable ξ) (hξ : ∀ u, |ξ u| ≤ 1) {a b : ℝ}
    (hab : uIcc a b ⊆ S) (v₀ : E) :
    HasFDerivAt (fun v => ∫ w in a..b, ξ w • Ψ w v) (∫ w in a..b, ξ w • fderiv ℝ (Ψ w) v₀) v₀ := by
  obtain ⟨hc, hd, hf⟩ := h
  have hK : IsCompact (uIcc a b ×ˢ closedBall v₀ 1) := isCompact_uIcc.prod (isCompact_closedBall _ _)
  have hKS : uIcc a b ×ˢ closedBall v₀ 1 ⊆ S ×ˢ (univ : Set E) :=
    prod_mono hab (subset_univ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKS)
  have hslice : ∀ v, ContinuousOn (fun w => Ψ w v) (uIcc a b) := fun v =>
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hab hw, mem_univ _⟩
  have hslice' : ContinuousOn (fun w => fderiv ℝ (Ψ w) v₀) (uIcc a b) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hab hw, mem_univ _⟩
  have hsub : Ι a b ⊆ uIcc a b := uIoc_subset_uIcc
  obtain ⟨C₀, hC₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hslice v₀)
  have hmeas : ∀ v, AEStronglyMeasurable (fun w => ξ w • Ψ w v) (volume.restrict (Ι a b)) := fun v =>
    hξm.aestronglyMeasurable.smul (((hslice v).mono hsub).aestronglyMeasurable measurableSet_uIoc)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F := fun v w => ξ w • Ψ w v) (F' := fun v w => ξ w • fderiv ℝ (Ψ w) v)
    (ball_mem_nhds v₀ zero_lt_one) (Eventually.of_forall fun v => hmeas v) ?_ ?_ ?_
    intervalIntegrable_const ?_
  · refine (intervalIntegrable_iff.2 ?_)
    have : IsFiniteMeasure (volume.restrict (Ι a b)) := by
      rw [uIoc_eq_union]
      exact isFiniteMeasure_restrict.2 ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨measure_Ioc_lt_top, measure_Ioc_lt_top⟩)).ne
    refine Integrable.of_bound (hmeas v₀) C₀
      ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun w hw => ?_))
    rw [norm_smul, Real.norm_eq_abs]
    calc |ξ w| * ‖Ψ w v₀‖ ≤ 1 * C₀ :=
          mul_le_mul (hξ w) (hC₀ w (hsub hw)) (norm_nonneg _) zero_le_one
      _ = C₀ := one_mul C₀
  · exact hξm.aestronglyMeasurable.smul ((hslice'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
  · refine Eventually.of_forall fun w hw v hv => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |ξ w| * ‖fderiv ℝ (Ψ w) v‖ ≤ 1 * C :=
          mul_le_mul (hξ w) (hC (w, v) ⟨hsub hw, ball_subset_closedBall hv⟩) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · exact Eventually.of_forall fun w hw v _ => ((hd w (hab (hsub hw)) v).hasFDerivAt).const_smul (ξ w)

end Generic

/-- The velocity embedding `v ↦ ((0, v), (0, 0))`. -/
@[expose] def vEmb (d : ℕ) : Pos d →L[ℝ] Phase d × Phase d :=
  (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

theorem hasFDerivAt_vEmb (z y : Phase d) (v₀ : Pos d) :
    HasFDerivAt (fun v : Pos d => ((z.1, v), y)) (vEmb d) v₀ := by
  have e : (fun v : Pos d => ((z.1, v), y)) = fun v => vEmb d v + ((z.1, 0), y) := by
    funext v
    simp [vEmb]
  rw [e]
  exact (vEmb d).hasFDerivAt.add_const _

theorem norm_inr_le_blkN {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : ℝ} (hH : 0 ≤ H)
    (D : Phase d →L[ℝ] V) : ‖D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤ blkN H D := by
  unfold blkN
  have := mul_nonneg hH (norm_nonneg (D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))))
  linarith

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem psi_param (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α t : ℝ) :
    IsParamC1On (Icc 0 (T : ℝ)) fun u (q : Phase d × Phase d) =>
      Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2) := by
  have hfl := flow_param hd hKreg hs hK hrange hw hf hZ (Icc 0 (T : ℝ)) t
  have h₁ : IsParamC1On (Icc 0 (T : ℝ)) fun u (q : Phase d × Phase d) => flowAt Zf u t q.1 :=
    IsParamC1On.comp (Γ := fun u z => flowAt Zf u t z) (Ψ := fun _ (q : Phase d × Phase d) => q.1) hfl
      (IsParamC1On.of_contDiff (g := fun q : Phase d × Phase d => q.1) contDiff_fst)
  have h₂ : IsParamC1On (Icc 0 (T : ℝ)) fun u (q : Phase d × Phase d) => flowAt Zf u t q.2 :=
    IsParamC1On.comp (Γ := fun u z => flowAt Zf u t z) (Ψ := fun _ (q : Phase d × Phase d) => q.2) hfl
      (IsParamC1On.of_contDiff (g := fun q : Phase d × Phase d => q.2) contDiff_snd)
  exact Lsharp_param hd hs hKreg hK hχ hf₀ hf hr₀ hM N δ H α h₁ h₂

/-- Direct chain rule for `v ↦ L♮_u(Z_{u,t}(x, v), Z_{u,t} y)`. -/
theorem lsharp_v_hasFDerivAt (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (z y : Phase d) :
    HasFDerivAt (fun v : Pos d => Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t (z.1, v)) (flowAt Zf u t y))
      (((KD1 K χ r₀ M N δ H α (flowAt Zf u t z) (flowAt Zf u t y) -
          ∫ q, f u q • KD1 K χ r₀ M N δ H α (flowAt Zf u t z) q).comp
        (fderiv ℝ (flowAt Zf u t) z)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) z.2 := by
  have hm := mean_hasFDerivAt hd hs hKreg hK hχ hr₀ hM N δ H α (f_integrable hf₀ hf hu) (flowAt Zf u t z)
  have e : (∫ q, f u q • (fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2)
      (flowAt Zf u t z, q)).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d))) =
      ∫ q, f u q • KD1 K χ r₀ M N δ H α (flowAt Zf u t z) q := by
    congr 1
    funext q
    rw [KD1_eq hχ hKreg hr₀ hM N δ H α]
  rw [e] at hm
  have hL : HasFDerivAt (fun a => Lsharp K χ r₀ M N δ H α (f u) a (flowAt Zf u t y))
      (KD1 K χ r₀ M N δ H α (flowAt Zf u t z) (flowAt Zf u t y) -
        ∫ q, f u q • KD1 K χ r₀ M N δ H α (flowAt Zf u t z) q) (flowAt Zf u t z) :=
    (Ksharp_hasFDerivAt_fst hχ hKreg hr₀ hM N δ H α (flowAt Zf u t z) (flowAt Zf u t y)).sub hm
  have hZd : HasFDerivAt (flowAt Zf u t) (fderiv ℝ (flowAt Zf u t) z) z :=
    (flowAt_regular hd hKreg hs hK hrange hw hf hZ).1 u t z
  have hin : HasFDerivAt (fun v : Pos d => ((z.1, v) : Phase d))
      (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) z.2 := hasFDerivAt_prodMk_right z.1 z.2
  exact (hL.comp z hZd).comp z.2 hin

/-- Identification of the `IsParamC1On` derivative along `vEmb`. -/
theorem dpsi_eq (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (N δ H α : ℝ) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (z y : Phase d) :
    (fderiv ℝ (fun q : Phase d × Phase d =>
        Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2)) (z, y)).comp (vEmb d) =
      ((KD1 K χ r₀ M N δ H α (flowAt Zf u t z) (flowAt Zf u t y) -
          ∫ q, f u q • KD1 K χ r₀ M N δ H α (flowAt Zf u t z) q).comp
        (fderiv ℝ (flowAt Zf u t) z)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := by
  have hΨ := (psi_param hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α t).2.1 u hu
  have h0 : HasFDerivAt (fun q : Phase d × Phase d =>
      Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2))
      (fderiv ℝ (fun q : Phase d × Phase d =>
        Lsharp K χ r₀ M N δ H α (f u) (flowAt Zf u t q.1) (flowAt Zf u t q.2)) (z, y)) ((z.1, z.2), y) :=
    (hΨ (z, y)).hasFDerivAt
  have h1 := h0.comp z.2 (hasFDerivAt_vEmb z y z.2)
  exact h1.unique (lsharp_v_hasFDerivAt hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H α hu z y)

/-- Pointwise velocity-derivative bound: `‖D_v L♮_u(Z(x,v), Z y)‖ ≤ Cb (C₁ g(Zz, Zy) + C₂ H)` for `|u − t| ≤ H ≤ 1`. -/
theorem dpsi_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ : ℝ} (hr₀ : 0 < r₀) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) :
    ∃ Cb C₁ C₂ : ℝ, 0 ≤ Cb ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ (κ K₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      H ≤ 1 → ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, |u - t| ≤ H → ∀ z y : Phase d,
      ‖((KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t z) (flowAt Zf u t y) -
          ∫ q, f u q • KD1 K χ r₀ M N δ H (alpha d e) (flowAt Zf u t z) q).comp
        (fderiv ℝ (flowAt Zf u t) z)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤
        Cb * (C₁ * gMaj N δ H (alpha d e) M r₀ (flowAt Zf u t z) (flowAt Zf u t y) + C₂ * H) := by
  obtain ⟨C₁, hC₁, hKD⟩ := KD1_blk_le hd hs hKreg hK hχ hαs hr₀
  obtain ⟨C₂, hC₂, hmb⟩ := mean_blk_le hd hs hKreg hK hχ hαs hr₀ hw hf₀ hf
  obtain ⟨Cb, hCb, hfb⟩ := flow_blk_le hd hKreg hs hK hrange hw hf hZ
  refine ⟨Cb, C₁, C₂, hCb, hC₁, hC₂, fun κ K₀ δ N H M hreg hH1 u hu t ht hut z y => ?_⟩
  obtain ⟨hN2, -, -, -, -, hNM, hMH, -⟩ := id hreg
  have hN0 : (0 : ℝ) < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hNM
  have hH : 0 < H := hM.trans_le hMH
  set a := flowAt Zf u t z
  set b := flowAt Zf u t y
  have h1 := hKD N δ H M hN0 hH hM a b
  have h2 := (hmb κ K₀ δ N H M hreg u hu a).2
  have hK0 : 0 ≤ H * ‖Ksharp K χ r₀ M N δ H (alpha d e) a b‖ := mul_nonneg hH.le (norm_nonneg _)
  calc _ ≤ blkN H ((KD1 K χ r₀ M N δ H (alpha d e) a b -
          ∫ q, f u q • KD1 K χ r₀ M N δ H (alpha d e) a q).comp (fderiv ℝ (flowAt Zf u t) z)) :=
        norm_inr_le_blkN hH.le _
    _ ≤ Cb * blkN H (KD1 K χ r₀ M N δ H (alpha d e) a b -
          ∫ q, f u q • KD1 K χ r₀ M N δ H (alpha d e) a q) := hfb H hH.le hH1 u hu t ht hut z _
    _ ≤ Cb * (C₁ * gMaj N δ H (alpha d e) M r₀ a b + C₂ * H) := by
        refine mul_le_mul_of_nonneg_left ((blkN_sub_le hH.le _ _).trans ?_) hCb
        linarith

end Flow


end KineticRiesz.Impl.LaneC.PropGradientAux
