module

public import KineticRiesz.Impl.LaneC.LemFieldderMeanZeroD

/-!
# lem:fieldder, step A1 infrastructure: differentiability of the summands `P_{ik}` (l.2253-2259)

The derivative-sum identity (`sum_vDeriv_pair`, LemFieldderDerivSum) needs every `∂₂` summand
differentiable at `v_k` and every `∂₁` summand differentiable at `v_i`.
- `PikU_differentiableAt_snd`, `PikE_differentiableAt_snd`: differentiability in the source velocity,
  everywhere (the matrix `velJacAt` depends only on the target).
- `PikE_ae_differentiableAt_fst`: in the target velocity `v_i`, for `P_t`-a.e. configuration
  (Rademacher + Fubini via `ae_differentiableAt_update`; PRD-32 route). `PikU` is differentiable in
  `v_i` everywhere (`PikU_differentiableAt_fst`, LemFieldderMeanZeroD).
Consumer: lem:fieldder A1/A2/A3 (the decomposition of `Σ_l (∂_{v_l} P_i) Δ_l`, l.2253-2259).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open scoped NNReal Interval

variable {d : ℕ}

/-- Second range: `P_{ik}` is differentiable in the source velocity, everywhere. -/
theorem PikU_differentiableAt_snd (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ : ℝ) {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : Phase d) (x₁ : Pos d) (x₀ : Pos d) :
    DifferentiableAt ℝ (fun x => PikU K χ r₀ M N δ H α f Zf t z (x₁, x)) x₀ := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfp := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have h2 : IsParamC1On (Icc 0 (T : ℝ)) fun r (x : Pos d) => flowAt Zf r t (x₁, x) :=
    hfp.comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have hzc : Continuous fun r : ℝ => flowAt Zf r t z :=
    hfl.comp' (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have h1 : IsParamC1On (Icc 0 (T : ℝ)) fun r (_ : Pos d) => flowAt Zf r t z :=
    IsParamC1On.const hzc.continuousOn
  have hL := Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α h1 h2
  have hc : ContinuousOn (fun r : ℝ => 1 - (t - r) / H) (Icc 0 (T : ℝ)) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).div_const H)).continuousOn
  have hΨ := IsParamC1On.smul_time hc hL
  have hab : uIcc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le (max_le (by linarith) ht.1)]
    exact Icc_subset_Icc (le_max_right _ _) ht.2
  exact (hΨ.hasFDerivAt_integral hab x₀).differentiableAt

/-- Third range: `P_{ik}` is differentiable in the source velocity, everywhere (`0 ≤ u ≤ t ≤ T`). -/
theorem PikE_differentiableAt_snd (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ)
    {t u : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) (z : Phase d) (x₁ : Pos d) (x₀ : Pos d) :
    DifferentiableAt ℝ (fun x => PikE K χ r₀ M N δ H α f Zf t u z (x₁, x)) x₀ := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hAc, -⟩ := velJacAt_props hd hK2 hs hKb hr hw hsol hZ u
  have hfp := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have h2 : IsParamC1On (Icc 0 (T : ℝ)) fun r (x : Pos d) => flowAt Zf r t (x₁, x) :=
    hfp.comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have hzc : Continuous fun r : ℝ => flowAt Zf r t z :=
    hfl.comp' (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have h1 : IsParamC1On (Icc 0 (T : ℝ)) fun r (_ : Pos d) => flowAt Zf r t z :=
    IsParamC1On.const hzc.continuousOn
  have hL := Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α h1 h2
  have hc1 : Continuous fun r : ℝ => velJacAt Zf u r (flowAt Zf r t z) :=
    hAc.comp (continuous_id.prodMk hzc)
  have hA : ContinuousOn (fun r : ℝ => (-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t z))
      (Icc 0 (T : ℝ)) :=
    (hc1.const_smul (-(t - u)⁻¹)).continuousOn
  have hΨ := IsParamC1On.clm_apply hA hL
  have hab : uIcc u t ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le hut]
    exact Icc_subset_Icc hu0 htT
  exact (hΨ.hasFDerivAt_integral hab x₀).differentiableAt

/-- `P_{ik}` (third range) as the `c • -∫ J (zf) (Bf)` form of `integral_clm_locLip`. -/
theorem PikE_eq_neg_smul {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α : ℝ}
    {f : ℝ → Phase d → ℝ} {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t u : ℝ) (z z' : Phase d) :
    PikE K χ r₀ M N δ H α f Zf t u z z' =
      (t - u)⁻¹ • -∫ w in u..t, velJacAt Zf u w (flowAt Zf w t z)
        (Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t z) (flowAt Zf w t z')) := by
  unfold PikE
  simp only [smul_apply]
  rw [intervalIntegral.integral_smul, neg_smul, smul_neg]

/-- Third range: for `P_t`-a.e. configuration, `P_{ik}` is differentiable in the target velocity
`v_i` (Rademacher in `v_i` + Fubini; `k ≠ i`, `0 ≤ u ≤ t ≤ T`). -/
theorem PikE_ae_differentiableAt_fst (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N' δ H α : ℝ)
    {t u : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) {N : ℕ} (i k : Fin N) (hik : k ≠ i)
    (μ₁ : Measure (Phase d)) [SigmaFinite μ₁] (hμ : μ₁ ≪ volume) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin N => μ₁), DifferentiableAt ℝ
      (fun v : Pos d => PikE K χ r₀ M N' δ H α f Zf t u ((Z i).1, v) (Z k)) (Z i).2 := by
  have ht : t ∈ Icc (0 : ℝ) T := ⟨hu0.trans hut, htT⟩
  have hu : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans htT⟩
  obtain ⟨hAc, Lj, Λ, hLj0, hΛ0, hJb, hJl⟩ := velJacAt_props hd hK2 hs hKb hr hw hsol hZ u
  have hfpg := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have hab : uIcc u t ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le hut]; exact Icc_subset_Icc hu0 htT
  -- joint continuity in `(Z, v)`
  have hzV : IsParamC1On (Icc 0 (T : ℝ)) fun w' (p : Config d N × Pos d) =>
      flowAt Zf w' t ((p.1 i).1, p.2) :=
    hfpg.comp (IsParamC1On.of_contDiff
      (by fun_prop : ContDiff ℝ 1 fun p : Config d N × Pos d => ((p.1 i).1, p.2)))
  have hkV : IsParamC1On (Icc 0 (T : ℝ)) fun w' (p : Config d N × Pos d) =>
      flowAt Zf w' t (p.1 k) :=
    hfpg.comp (IsParamC1On.of_contDiff
      (by fun_prop : ContDiff ℝ 1 fun p : Config d N × Pos d => p.1 k))
  have hBV := Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N' δ H α hzV hkV
  have hcont := integral_clm_continuous (J := velJacAt Zf u)
    (zf := fun w' (p : Config d N × Pos d) => flowAt Zf w' t ((p.1 i).1, p.2))
    (Bf := fun w' (p : Config d N × Pos d) =>
      Lsharp K χ r₀ M N' δ H α (f w') (flowAt Zf w' t ((p.1 i).1, p.2)) (flowAt Zf w' t (p.1 k)))
    T.2 hAc hzV.1 hBV.1 u t (t - u)⁻¹
  refine ae_differentiableAt_update μ₁ hμ i
    (F := fun Z v => PikE K χ r₀ M N' δ H α f Zf t u ((Z i).1, v) (Z k)) ?_ ?_ ?_
  · refine hcont.congr fun p => ?_
    show _ = PikE K χ r₀ M N' δ H α f Zf t u ((p.1 i).1, p.2) (p.1 k)
    rw [PikE_eq_neg_smul]
    refine congrArg (fun I : Pos d => (t - u)⁻¹ • -I)
      (intervalIntegral.integral_congr fun w' hw' => ?_)
    obtain ⟨h1, h2⟩ := hab hw'
    have hcl : max 0 (min w' (T : ℝ)) = w' := by rw [min_eq_left h2, max_eq_right h1]
    exact congrArg (fun x : ℝ => velJacAt Zf u x (flowAt Zf x t ((p.1 i).1, p.2))
      (Lsharp K χ r₀ M N' δ H α (f x) (flowAt Zf x t ((p.1 i).1, p.2)) (flowAt Zf x t (p.1 k)))) hcl
  · intro Z v
    funext v'
    simp only [Function.update_self, Function.update_of_ne hik]
  · intro Z
    have h2 : IsParamC1On (Icc 0 (T : ℝ)) fun r (x : Pos d) => flowAt Zf r t ((Z i).1, x) :=
      hfpg.comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
    have h3 : IsParamC1On (Icc 0 (T : ℝ)) fun r (_ : Pos d) => flowAt Zf r t (Z k) :=
      hfpg.comp (IsParamC1On.of_contDiff contDiff_const)
    have hB := Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N' δ H α h2 h3
    have hloc := integral_clm_locLip hab hAc hLj0 hΛ0 hJb hJl h2 hB (t - u)⁻¹
    show LocallyLipschitz fun v => PikE K χ r₀ M N' δ H α f Zf t u ((Z i).1, v) (Z k)
    simp only [PikE_eq_neg_smul]
    exact hloc

end KineticRiesz.Impl.LaneC.LemFieldderAux
