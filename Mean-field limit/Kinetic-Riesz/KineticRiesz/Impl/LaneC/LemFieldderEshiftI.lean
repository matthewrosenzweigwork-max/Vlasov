module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftDiff
public import KineticRiesz.Impl.LaneC.LemFieldderJacLip
public import KineticRiesz.Impl.LaneC.LemFieldderAeUpdate

/-!
# lem:fieldder, conjunct 1, third range, `k = i`

Consumer: lem:fieldder conjunct 1. `v_i ↦ E_i^{ij}(u)/τ` is locally Lipschitz: the flow Jacobian is
Lipschitz (`flowAt_jac_lip`) and `B_i^{ij}(w)` is `C¹`. The map is also jointly continuous in
`(Z, v_i)`, so by `ae_differentiableAt_update` it is differentiable at `v_i` for `P_t`-a.e. `Z`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff Interval

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- Uniform bounds on a compact time interval and a closed unit ball in the state. -/
theorem IsParamC1On.lip_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℝ}
    {Ψ : ℝ → E → F} (h : IsParamC1On S Ψ) {a b : ℝ} (hab : uIcc a b ⊆ S) (v₀ : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ uIcc a b, ∀ v ∈ closedBall v₀ 1, ∀ v' ∈ closedBall v₀ 1,
      ‖Ψ w v‖ ≤ C ∧ ‖Ψ w v - Ψ w v'‖ ≤ C * ‖v - v'‖ := by
  obtain ⟨hc, hd, hf⟩ := h
  have hK : IsCompact (uIcc a b ×ˢ closedBall v₀ 1) := isCompact_uIcc.prod (isCompact_closedBall _ _)
  have hKS : uIcc a b ×ˢ closedBall v₀ 1 ⊆ S ×ˢ (univ : Set E) := prod_mono hab (subset_univ _)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hc.mono hKS)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hf.mono hKS)
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun w hw v hv v' hv' => ⟨?_, ?_⟩⟩
  · exact (hC₁ (w, v) ⟨hw, hv⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := Ψ w)
      (f' := fderiv ℝ (Ψ w)) (s := closedBall v₀ 1)
      (fun y _ => (hd w (hab hw) y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => (hC₂ (w, y) ⟨hw, hy⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (convex_closedBall _ _) hv' hv

/-- `B_i^{ij}(w)` along any `IsParamC1On` family of configurations. -/
theorem Bfield_param_gen (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Zfam : ℝ → E → Config d N)
    (hZfam : ∀ m, IsParamC1On (Icc 0 (T : ℝ)) fun w p => Zfam w p m) (i j : Fin N) (t : ℝ) :
    IsParamC1On (Icc 0 (T : ℝ)) fun w p => Bfield K χ r₀ M δ H α f Zf src (Zfam w p) i j t w := by
  have hfl := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  unfold Bfield
  refine IsParamC1On.smul_time continuousOn_const (IsParamC1On.sum _ fun m _ => ?_)
  exact Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM (N : ℝ) δ H α (hfl.comp (hZfam i))
    (hfl.comp (hZfam m))

/-- The configuration with `v_i` replaced, as a smooth function of `(Z, v)`. -/
theorem updatePair_param {N : ℕ} (S : Set ℝ) (i m : Fin N) :
    IsParamC1On S fun (_ : ℝ) (p : Config d N × Pos d) =>
      Function.update p.1 i ((p.1 i).1, p.2) m := by
  by_cases hm : m = i
  · subst hm
    simp only [Function.update_self]
    exact IsParamC1On.of_contDiff
      (by fun_prop : ContDiff ℝ 1 fun p : Config d N × Pos d => ((p.1 m).1, p.2))
  · simp only [Function.update_of_ne hm]
    exact IsParamC1On.of_contDiff (by fun_prop : ContDiff ℝ 1 fun p : Config d N × Pos d => p.1 m)

/-- The velocity Jacobian `∂_v X_{u,w}` at `z`: `fst ∘ D Z_{u,w}(z) ∘ inr`. -/
@[expose] noncomputable def velJacAt {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (u w : ℝ) (z : Phase d) :
    Pos d →L[ℝ] Pos d :=
  (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
    ((fderiv ℝ (flowAt Zf u w) z).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))

theorem norm_fst_comp_inr_le {A : Phase d →L[ℝ] Phase d} :
    ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))‖ ≤ ‖A‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one _ _ _)
    (norm_nonneg _)).trans ?_
  rw [mul_one]

/-- Continuity, bound and Lipschitz bound of the velocity Jacobian. -/
theorem velJacAt_props (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (u : ℝ) :
    Continuous (fun q : ℝ × Phase d => velJacAt Zf u q.1 q.2) ∧
    ∃ Lj Λ : ℝ, 0 ≤ Lj ∧ 0 ≤ Λ ∧ (∀ w' z, ‖velJacAt Zf u w' z‖ ≤ Lj) ∧
      ∀ w' z z', ‖velJacAt Zf u w' z - velJacAt Zf u w' z'‖ ≤ Λ * ‖z - z'‖ := by
  obtain ⟨-, -, hJ, ⟨Lj, hLj⟩⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Λ, hΛ0, hΛ⟩ := flowAt_jac_lip hd hK2 hs hKb hr hw hsol hZ
  refine ⟨?_, Lj, Λ, (norm_nonneg _).trans (hLj 0 0 0), hΛ0, fun w' z =>
    norm_fst_comp_inr_le.trans (hLj _ _ _), fun w' z z' => ?_⟩
  · have h1 : Continuous fun q : ℝ × Phase d => fderiv ℝ (flowAt Zf u q.1) q.2 :=
      hJ.comp (continuous_const.prodMk continuous_id)
    exact continuous_const.clm_comp (h1.clm_comp continuous_const)
  · have e : velJacAt Zf u w' z - velJacAt Zf u w' z' = (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        ((fderiv ℝ (flowAt Zf u w') z - fderiv ℝ (flowAt Zf u w') z').comp
          (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) := by
      simp only [velJacAt, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [e]
    exact norm_fst_comp_inr_le.trans (hΛ _ _ _ _)

/-- `E_i^{ij}(u)` as the time integral of `velJacAt` applied to `B_i^{ij}`. -/
theorem Eshift_eq_velJac (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) {N : ℕ} (src : Finset (Fin N)) (Z : Config d N)
    (i j : Fin N) (t u : ℝ) :
    Eshift K χ r₀ M δ H α f Zf src Z i j t u = -∫ w' in u..t,
      velJacAt Zf u w' (flowAt Zf w' t (Z i)) (Bfield K χ r₀ M δ H α f Zf src Z i j t w') := by
  obtain ⟨hD, -, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  simp only [Eshift]
  congr 1
  refine intervalIntegral.integral_congr fun w' _ => ?_
  simp only [velJacAt]
  rw [(velJac_hasFDerivAt (hD u w' _)).fderiv]

/-- Pointwise Lipschitz bound of `A(z) b` from bounds on the factors. -/
theorem clm_apply_sub_le {A₁ A₂ : Pos d →L[ℝ] Pos d} {b₁ b₂ : Pos d} {La Λ Cb ez eb : ℝ}
    (hA₁ : ‖A₁‖ ≤ La) (hA : ‖A₁ - A₂‖ ≤ Λ * ez) (hb₂ : ‖b₂‖ ≤ Cb) (hb : ‖b₁ - b₂‖ ≤ eb)
    (hLa : 0 ≤ La) (hΛ : 0 ≤ Λ * ez) :
    ‖A₁ b₁ - A₂ b₂‖ ≤ La * eb + Λ * ez * Cb := by
  have e : A₁ b₁ - A₂ b₂ = A₁ (b₁ - b₂) + (A₁ - A₂) b₂ := by
    rw [map_sub, ContinuousLinearMap.sub_apply]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (A₁.le_opNorm _).trans (mul_le_mul hA₁ hb (norm_nonneg _) hLa)
  · exact ((A₁ - A₂).le_opNorm _).trans (mul_le_mul hA hb₂ (norm_nonneg _) hΛ)

/-- Continuity in the parameter of `c • -∫_u^t J(πw)(z(πw,p)) B(πw,p) dw`, `π` the clamp to `[0,T]`. -/
theorem integral_clm_continuous {V : Type*} [TopologicalSpace V]
    {J : ℝ → Phase d → (Pos d →L[ℝ] Pos d)} {zf : ℝ → V → Phase d} {Bf : ℝ → V → Pos d}
    {T : ℝ} (hT : 0 ≤ T) (hJ : Continuous fun q : ℝ × Phase d => J q.1 q.2)
    (hz : ContinuousOn (fun q : ℝ × V => zf q.1 q.2) (Icc 0 T ×ˢ univ))
    (hB : ContinuousOn (fun q : ℝ × V => Bf q.1 q.2) (Icc 0 T ×ˢ univ)) (u t c : ℝ) :
    Continuous fun p : V => c • -∫ w in u..t,
      J (max 0 (min w T)) (zf (max 0 (min w T)) p) (Bf (max 0 (min w T)) p) := by
  have hπ : Continuous fun w : ℝ => max 0 (min w T) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hm : ∀ q : V × ℝ, (max 0 (min q.2 T), q.1) ∈ Icc 0 T ×ˢ (univ : Set V) := fun q =>
    ⟨⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩, mem_univ _⟩
  have hg : Continuous fun q : V × ℝ => (max 0 (min q.2 T), q.1) :=
    (hπ.comp continuous_snd).prodMk continuous_fst
  have hz' : Continuous fun q : V × ℝ => zf (max 0 (min q.2 T)) q.1 := hz.comp_continuous hg hm
  have hB' : Continuous fun q : V × ℝ => Bf (max 0 (min q.2 T)) q.1 := hB.comp_continuous hg hm
  have hJ' : Continuous fun q : V × ℝ => J (max 0 (min q.2 T)) (zf (max 0 (min q.2 T)) q.1) :=
    hJ.comp ((hπ.comp continuous_snd).prodMk hz')
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (p : V) (w : ℝ) => J (max 0 (min w T)) (zf (max 0 (min w T)) p)
      (Bf (max 0 (min w T)) p)) (hJ'.clm_apply hB') u t
  exact (h.neg).const_smul c

/-- Local Lipschitz bound for `v ↦ c • -∫_u^t J(w, z(w,v)) B(w,v) dw` when `J` is bounded and
Lipschitz in `z` and `z, B` are `IsParamC1On`. -/
theorem integral_clm_locLip {J : ℝ → Phase d → (Pos d →L[ℝ] Pos d)} {zf : ℝ → Pos d → Phase d}
    {Bf : ℝ → Pos d → Pos d} {S : Set ℝ} {u t : ℝ} (hsub : uIcc u t ⊆ S)
    (hJ : Continuous fun q : ℝ × Phase d => J q.1 q.2) {Lj Λ : ℝ} (hLj0 : 0 ≤ Lj) (hΛ0 : 0 ≤ Λ)
    (hJb : ∀ w z, ‖J w z‖ ≤ Lj) (hJl : ∀ w z z', ‖J w z - J w z'‖ ≤ Λ * ‖z - z'‖)
    (hz : IsParamC1On S zf) (hB : IsParamC1On S Bf) (c : ℝ) :
    LocallyLipschitz fun v : Pos d => c • -∫ w in u..t, J w (zf w v) (Bf w v) := by
  intro v₀
  obtain ⟨Cz, hCz0, hCz⟩ := hz.lip_ball hsub v₀
  obtain ⟨Cb, hCb0, hCb⟩ := hB.lip_ball hsub v₀
  have hii : ∀ v, IntervalIntegrable (fun w => J w (zf w v) (Bf w v)) volume u t := by
    intro v
    refine ContinuousOn.intervalIntegrable ?_
    have h1 : ContinuousOn (fun w => Bf w v) (uIcc u t) :=
      hB.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun w hw => ⟨hsub hw, mem_univ _⟩
    have h2 : ContinuousOn (fun w => zf w v) (uIcc u t) :=
      hz.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun w hw => ⟨hsub hw, mem_univ _⟩
    have h3 : ContinuousOn (fun w => J w (zf w v)) (uIcc u t) :=
      hJ.comp_continuousOn (continuousOn_id.prodMk h2)
    exact h3.clm_apply h1
  set Kc : ℝ := ‖c‖ * |t - u| * (Lj * Cb + Λ * Cz * Cb) with hKc
  refine ⟨Kc.toNNReal, closedBall v₀ 1, closedBall_mem_nhds _ one_pos, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun v hv v' hv' => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), ← smul_sub, norm_smul,
    neg_sub_neg, norm_sub_rev, ← intervalIntegral.integral_sub (hii v) (hii v')]
  have hpt : ∀ w ∈ Ι u t, ‖J w (zf w v) (Bf w v) - J w (zf w v') (Bf w v')‖ ≤
      (Lj * Cb + Λ * Cz * Cb) * ‖v - v'‖ := by
    intro w hw
    have hw' := uIoc_subset_uIcc hw
    obtain ⟨-, hzl⟩ := hCz w hw' v hv v' hv'
    obtain ⟨-, hbl⟩ := hCb w hw' v hv v' hv'
    obtain ⟨hbb, -⟩ := hCb w hw' v' hv' v hv
    have h := clm_apply_sub_le (hJb w _) ((hJl w _ _).trans (mul_le_mul_of_nonneg_left hzl hΛ0))
      hbb hbl hLj0 (by positivity)
    refine h.trans (le_of_eq ?_)
    ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  calc ‖c‖ * ‖∫ w in u..t, (J w (zf w v) (Bf w v) - J w (zf w v') (Bf w v'))‖
      ≤ ‖c‖ * ((Lj * Cb + Λ * Cz * Cb) * ‖v - v'‖ * |t - u|) :=
        mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = Kc * ‖v - v'‖ := by rw [hKc]; ring

/-- The `B_i^{ij}` family in `(Z, v_i)`. -/
theorem BfPair_param (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {s CK : ℝ} (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (i j : Fin N) {t u : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) (hu : u ∈ Icc 0 (T : ℝ)) :
    IsParamC1On (Icc 0 (T : ℝ)) fun w' (p : Config d N × Pos d) =>
      Bfield K χ r₀ M δ H α f Zf src (Function.update p.1 i ((p.1 i).1, p.2)) i j t w' :=
  Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src _
    (fun m => updatePair_param _ i m) i j t

/-- `E_i^{ij}(u)` with `v_i` replaced, rewritten through `velJacAt` and the clamped time. -/
theorem EshiftI_eq (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {s CK : ℝ} (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (i j : Fin N) {t u : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) (hu : u ∈ Icc 0 (T : ℝ)) (Z : Config d N) (v : Pos d) :
    Eshift K χ r₀ M δ H α f Zf src (Function.update Z i ((Z i).1, v)) i j t u =
      -∫ w' in u..t, velJacAt Zf u (max 0 (min w' T))
        (flowAt Zf (max 0 (min w' T)) t ((Z i).1, v))
        (Bfield K χ r₀ M δ H α f Zf src (Function.update Z i ((Z i).1, v)) i j t
          (max 0 (min w' T))) := by
  rw [Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ H α src _ i j t u]
  congr 1
  refine intervalIntegral.integral_congr fun w' hw' => ?_
  have hw'' := uIcc_subset_Icc hu ht hw'
  simp only [min_eq_left hw''.2, max_eq_right hw''.1, Function.update_self]


/-- `v_i ↦ c E_i^{ij}(u)` (with `v_i` replaced) is locally Lipschitz. -/
theorem EshiftI_locLip (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {s CK : ℝ} (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (i j : Fin N) {t u : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) (hu : u ∈ Icc 0 (T : ℝ)) (c : ℝ) (Z : Config d N) :
    LocallyLipschitz fun v : Pos d =>
      c • Eshift K χ r₀ M δ H α f Zf src (Function.update Z i ((Z i).1, v)) i j t u := by
  obtain ⟨hAc, Lj, Λ, hLj0, hΛ0, hLj, hΛ⟩ := velJacAt_props hd hK2 hs hKb hr hw hsol hZ u
  have hBp := (BfPair_param hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j ht hu).comp
    (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id) :
      IsParamC1On (Icc 0 (T : ℝ)) fun (_ : ℝ) (v : Pos d) => (Z, v))
  have hfp : IsParamC1On (Icc 0 (T : ℝ)) fun w' (v : Pos d) => flowAt Zf w' t ((Z i).1, v) :=
    (flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t).comp
      (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have e : (fun v : Pos d =>
      c • Eshift K χ r₀ M δ H α f Zf src (Function.update Z i ((Z i).1, v)) i j t u) =
      fun v : Pos d => c • -∫ w' in u..t, velJacAt Zf u w' (flowAt Zf w' t ((Z i).1, v))
        (Bfield K χ r₀ M δ H α f Zf src (Function.update Z i ((Z i).1, v)) i j t w') := by
    funext v
    rw [Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ χ r₀ M δ H α src _ i j t u,
      Function.update_self]
  rw [e]
  exact integral_clm_locLip (J := velJacAt Zf u)
    (zf := fun w' (v : Pos d) => flowAt Zf w' t ((Z i).1, v))
    (Bf := fun w' (v : Pos d) => Bfield K χ r₀ M δ H α f Zf src
      (Function.update Z i ((Z i).1, v)) i j t w')
    (uIcc_subset_Icc hu ht) hAc hLj0 hΛ0 hLj hΛ hfp hBp c

/-- Third range, `k = i`: for `P_t`-a.e. `Z`, `v_i ↦ c E_i^{ij}(u)` is differentiable at `v_i`
(`u, t ∈ [0,T]`). -/
theorem Eshift_ae_differentiableAt_self (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {s CK : ℝ} (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ}
    (src : Finset (Fin N)) (i j : Fin N) {t u : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) (hu : u ∈ Icc 0 (T : ℝ)) (c : ℝ)
    (μ₁ : Measure (Phase d)) [SigmaFinite μ₁] (hμ : μ₁ ≪ volume) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => μ₁), DifferentiableAt ℝ (fun v : Pos d =>
      c • Eshift K χ r₀ M δ H α f Zf src (Function.update Z i ((Z i).1, v)) i j t u) (Z i).2 := by
  obtain ⟨hAc, -⟩ := velJacAt_props hd hK2 hs hKb hr hw hsol hZ u
  have hBp := BfPair_param hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j ht hu
  have hfp : IsParamC1On (Icc 0 (T : ℝ)) fun w' (p : Config d N × Pos d) =>
      flowAt Zf w' t ((p.1 i).1, p.2) :=
    (flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t).comp
      (IsParamC1On.of_contDiff
        (by fun_prop : ContDiff ℝ 1 fun p : Config d N × Pos d => ((p.1 i).1, p.2)))
  have hcont := integral_clm_continuous (J := velJacAt Zf u)
    (zf := fun w' (p : Config d N × Pos d) => flowAt Zf w' t ((p.1 i).1, p.2))
    (Bf := fun w' (p : Config d N × Pos d) => Bfield K χ r₀ M δ H α f Zf src
      (Function.update p.1 i ((p.1 i).1, p.2)) i j t w') T.2 hAc hfp.1 hBp.1 u t c
  refine ae_differentiableAt_update μ₁ hμ i ?_ ?_ ?_
  · refine hcont.congr fun p => ?_
    show _ = c • Eshift K χ r₀ M δ H α f Zf src (Function.update p.1 i ((p.1 i).1, p.2)) i j t u
    rw [EshiftI_eq hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j ht hu p.1 p.2]
    rfl
  · intro Z v
    funext v'
    simp only [Function.update_idem, Function.update_self]
  · intro Z
    exact EshiftI_locLip hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src i j ht hu c Z

end KineticRiesz.Impl.LaneC.LemFieldderAux
