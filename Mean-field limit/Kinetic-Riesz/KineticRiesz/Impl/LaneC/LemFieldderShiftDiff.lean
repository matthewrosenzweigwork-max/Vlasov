module

public import KineticRiesz.Impl.LaneC.LemFieldderParam
public import KineticRiesz.Impl.LaneC.LemFieldderMean
public import KineticRiesz.Impl.LaneC.LemFieldderFlow
public import KineticRiesz.Frozen.LaneC.Sec2.Ushift
public import KineticRiesz.Frozen.LaneC.Sec2.Eshift

/-!
# lem:fieldder, conjunct 1: differentiability of the shifts in the endpoint velocities

Consumer: lem:fieldder conjunct 1. In the second range `P_i = U_i^{ij}` is differentiable in every
`v_k`. In the third range `P_i = E_i^{ij}(u)/τ` is differentiable in every `v_k` with `k ≠ i`.
The case `k = i` involves the flow Jacobian at `z_i(w)` and is treated separately.

Both follow from `IsParamC1On` (`B_i^{ij}(w)` is `C¹` in `v_k`, continuously in `w ∈ [0,T]`) and
differentiation under the time integral.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- The flow `z ↦ Z_{w,t} z` is `C¹`, continuously in `w`. -/
theorem flow_param (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) (S : Set ℝ) (t : ℝ) :
    IsParamC1On S fun w z => flowAt Z w t z := by
  obtain ⟨hD, hc, hJ, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hm : Continuous fun q : ℝ × Phase d => (q.1, t, q.2) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  exact ⟨(hc.comp hm).continuousOn, fun w _ z => (hD w t z).differentiableAt,
    (hJ.comp hm).continuousOn⟩

/-- The subtracted mean `m_w(z) = ∫ f_w(y) K^♮(z, y) dy` is `C¹` in `z`, continuously in
`w ∈ [0,T]`. -/
theorem mean_param (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) :
    IsParamC1On (Icc 0 T) fun w z => ∫ y, f w y • Ksharp K χ r₀ M N δ H α z y := by
  set J : Phase d × Phase d → Pos d := fun q => Ksharp K χ r₀ M N δ H α q.1 q.2 with hJ
  have hJc : ContDiff ℝ 2 J := Ksharp_contDiff hχ hK2 hr₀ hM N δ H α
  have hJfc : Continuous (fderiv ℝ J) := hJc.continuous_fderiv (by norm_num)
  obtain ⟨B, hB0, hB⟩ := Ksharp_fderiv_bound hd hs hK2 hKb hχ hr₀ hM N δ H α
  set G' : Phase d × Phase d → (Phase d →L[ℝ] Pos d) := fun p =>
    (fderiv ℝ J p).comp (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)) with hG'
  have hG'c : Continuous G' := hJfc.clm_comp continuous_const
  have hG'b : ∀ p, ‖G' p‖ ≤ B := fun p =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hB p).2
      (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _) hB0).trans (by rw [mul_one]))
  refine ⟨mean_continuousOn hf₀ hsol hJc.continuous (fun p => (hB p).1), fun t ht z =>
    (mean_hasFDerivAt hd hs hK2 hKb hχ hr₀ hM N δ H α (f_integrable hf₀ hsol ht) z).differentiableAt,
    ?_⟩
  refine (mean_continuousOn hf₀ hsol hG'c hG'b).congr fun q hq => ?_
  exact (mean_hasFDerivAt hd hs hK2 hKb hχ hr₀ hM N δ H α (f_integrable hf₀ hsol hq.1) q.2).fderiv

/-- `L^♮_w(Ψ₁, Ψ₂)` of two `IsParamC1On` families. -/
theorem Lsharp_param (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ₁ Ψ₂ : ℝ → E → Phase d} (h₁ : IsParamC1On (Icc 0 T) Ψ₁)
    (h₂ : IsParamC1On (Icc 0 T) Ψ₂) :
    IsParamC1On (Icc 0 T) fun w v => Lsharp K χ r₀ M N δ H α (f w) (Ψ₁ w v) (Ψ₂ w v) := by
  have hJ : IsParamC1On (Icc 0 T) fun (_ : ℝ) (q : Phase d × Phase d) =>
      Ksharp K χ r₀ M N δ H α q.1 q.2 :=
    IsParamC1On.of_contDiff ((Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).of_le (by norm_num))
  exact (hJ.comp (h₁.prodMk h₂)).sub
    ((mean_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α).comp h₁)

/-- A single label of an updated configuration, as a family in the updated velocity. -/
theorem update_param {N : ℕ} (S : Set ℝ) (Z : Config d N) (k m : Fin N) :
    IsParamC1On S fun (_ : ℝ) (v : Pos d) => Function.update Z k ((Z k).1, v) m := by
  by_cases hm : m = k
  · subst hm
    simp only [Function.update_self]
    exact IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id)
  · simp only [Function.update_of_ne hm]
    exact IsParamC1On.const continuousOn_const

/-- `B_i^{ij}(w)` of the configuration with `v_k` replaced is `C¹` in `v_k`, continuously in
`w ∈ [0,T]`. -/
theorem Bfield_param (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) (i j k : Fin N) (t : ℝ) :
    IsParamC1On (Icc 0 (T : ℝ)) fun w v =>
      Bfield K χ r₀ M δ H α f Zf src (Function.update Z k ((Z k).1, v)) i j t w := by
  have hfl := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have hlab : ∀ m, IsParamC1On (Icc 0 (T : ℝ)) fun w (v : Pos d) =>
      flowAt Zf w t (Function.update Z k ((Z k).1, v) m) := fun m =>
    hfl.comp (update_param _ Z k m)
  unfold Bfield
  refine IsParamC1On.smul_time continuousOn_const (IsParamC1On.sum _ fun m _ => ?_)
  exact Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM (N : ℝ) δ H α (hlab i) (hlab m)

/-- Second range: `v_k ↦ U_i^{ij}` is differentiable for every `k` (`t ∈ [0,T]`, `H ≥ 0`). -/
theorem Ushift_differentiableAt (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) {H : ℝ} (hH : 0 ≤ H) (α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (Z : Config d N) (i j k : Fin N) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ))
    (v₀ : Pos d) :
    DifferentiableAt ℝ (fun v : Pos d =>
      Ushift K χ r₀ M δ H α f Zf src (Function.update Z k ((Z k).1, v)) i j t) v₀ := by
  have hB := Bfield_param hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src Z i j k t
  have hc : ContinuousOn (fun w : ℝ => 1 - (t - w) / H) (Icc 0 (T : ℝ)) := by fun_prop
  have hsub : uIcc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) :=
    uIcc_subset_Icc ⟨le_max_right _ _, max_le (by linarith [ht.2]) T.2⟩ ht
  exact ((hB.smul_time hc).hasFDerivAt_integral hsub v₀).differentiableAt

/-- The velocity Jacobian `∂_v X_{u,w}` at `z`, as a composition with the full Jacobian. -/
theorem velJac_hasFDerivAt {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {u w : ℝ} {x v : Pos d} (hD : HasFDerivAt (flowAt Zf u w) (fderiv ℝ (flowAt Zf u w) (x, v)) (x, v)) :
    HasFDerivAt (fun v' : Pos d => (flowAt Zf u w (x, v')).1)
      ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        ((fderiv ℝ (flowAt Zf u w) (x, v)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))) v :=
  hasFDerivAt_fst.comp v (hD.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v))

/-- Third range, `k ≠ i`: `v_k ↦ E_i^{ij}(u)/τ` is differentiable (`u, t ∈ [0,T]`). -/
theorem Eshift_differentiableAt_ne (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (Z : Config d N) (i j k : Fin N) (hki : k ≠ i) {t u : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) (hu : u ∈ Icc 0 (T : ℝ)) (c : ℝ) (v₀ : Pos d) :
    DifferentiableAt ℝ (fun v : Pos d =>
      c • Eshift K χ r₀ M δ H α f Zf src (Function.update Z k ((Z k).1, v)) i j t u) v₀ := by
  obtain ⟨hD, hc, hJ, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hB := Bfield_param hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src Z i j k t
  set A : ℝ → (Pos d →L[ℝ] Pos d) := fun w' =>
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      ((fderiv ℝ (flowAt Zf u w') (flowAt Zf w' t (Z i))).comp
        (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) with hA
  have hAc : Continuous A := by
    have hz : Continuous fun w' : ℝ => flowAt Zf w' t (Z i) :=
      hc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (t, Z i)))
    have hpath : Continuous fun w' : ℝ => (u, w', flowAt Zf w' t (Z i)) :=
      continuous_const.prodMk (continuous_id.prodMk hz)
    have h1 : Continuous fun w' : ℝ => fderiv ℝ (flowAt Zf u w') (flowAt Zf w' t (Z i)) :=
      hJ.comp hpath
    exact continuous_const.clm_comp (h1.clm_comp continuous_const)
  have hAeq : ∀ v w', fderiv ℝ (fun v' : Pos d =>
      (flowAt Zf u w' ((flowAt Zf w' t (Function.update Z k ((Z k).1, v) i)).1, v')).1)
      (flowAt Zf w' t (Function.update Z k ((Z k).1, v) i)).2 = A w' := fun v w' => by
    rw [Function.update_of_ne (Ne.symm hki)]
    exact (velJac_hasFDerivAt (hD u w' _)).fderiv
  have heq : (fun v : Pos d =>
      c • Eshift K χ r₀ M δ H α f Zf src (Function.update Z k ((Z k).1, v)) i j t u) =
      fun v => c • -∫ w' in u..t, A w'
        (Bfield K χ r₀ M δ H α f Zf src (Function.update Z k ((Z k).1, v)) i j t w') := by
    funext v
    simp only [Eshift, hAeq]
  rw [heq]
  exact (((hB.clm_apply hAc.continuousOn).hasFDerivAt_integral
    (uIcc_subset_Icc hu ht) v₀).differentiableAt.neg).const_smul c

end KineticRiesz.Impl.LaneC.LemFieldderAux
