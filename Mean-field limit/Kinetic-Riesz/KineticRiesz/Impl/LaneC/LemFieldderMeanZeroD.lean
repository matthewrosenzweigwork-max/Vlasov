module

public import KineticRiesz.Impl.LaneC.LemFieldderMeanZero

/-!
# lem:fieldder, mean zero, derivative form: `E_k ∂_{v_i} P_{ik} = 0` (l.2318-2319)

"Hence `E_k ∂_{v_i} P_{ik} = 0`." Consumer: step A2 of lem:fieldder (the `Δ_i` term, l.2316-2326).

`x ↦ ∫ f_t(z) P_{ik}((x_i, x), z) dz` vanishes identically (`LemFieldderMeanZero`), and `P_{ik}` is
bounded and Lipschitz in the velocity `x`, uniformly in `z`; differentiation under the integral
(`hasFDerivAt_integral_of_dominated_loc_of_lip'`) gives `∫ f_t(z) ∂_x P_{ik}(·, z) dz = 0` wherever
`x ↦ P_{ik}((x_i,x), z)` is differentiable for a.e. `z`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open scoped NNReal Interval

variable {d : ℕ}

/-- Differentiation of an identically centered family: if `∫ g • P x = 0` for every `x`, `P` is
bounded and uniformly Lipschitz in `x`, and `P(·, a)` is differentiable at `x₀` for a.e. `a`, then
`∫ g • ∂_x P(x₀, ·) = 0`. -/
theorem integral_fderiv_eq_zero_of_lip {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {P : E → α → F} {g : α → ℝ} (hg : Integrable g μ) {C : ℝ}
    (h0 : ∀ x, ∫ a, g a • P x a ∂μ = 0) (hmeas : ∀ x, AEStronglyMeasurable (P x) μ)
    (hbd : ∀ x a, ‖P x a‖ ≤ C) (hlip : ∀ a x x', ‖P x a - P x' a‖ ≤ C * ‖x - x'‖) {x₀ : E}
    (hD : AEStronglyMeasurable (fun a => fderiv ℝ (fun x => P x a) x₀) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableAt ℝ (fun x => P x a) x₀) :
    ∫ a, g a • fderiv ℝ (fun x => P x a) x₀ ∂μ = 0 := by
  have hl : ∀ᵐ a ∂μ, ∀ x ∈ (univ : Set E),
      ‖g a • P x a - g a • P x₀ a‖ ≤ |g a| * C * ‖x - x₀‖ := by
    refine ae_of_all _ fun a x _ => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip a x x₀) (abs_nonneg _)
  have hd := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ)
    (F := fun x a => g a • P x a) (F' := fun a => g a • fderiv ℝ (fun x => P x a) x₀) (x₀ := x₀)
    (bound := fun a => |g a| * C) univ_mem
    (fun x _ => hg.aestronglyMeasurable.smul (hmeas x))
    (hg.smul_of_top_left (memLp_top_of_bound (hmeas x₀) C (ae_of_all _ fun a => hbd x₀ a)))
    (hg.aestronglyMeasurable.smul hD) hl (hg.abs.mul_const C)
    (hdiff.mono fun a ha => ha.hasFDerivAt.const_smul (g a))
  have hz : (fun x => ∫ a, g a • P x a ∂μ) = fun _ => (0 : F) := funext h0
  have h2 := hd.2
  rw [hz] at h2
  exact h2.unique (hasFDerivAt_const 0 x₀)

/-- `(r, p, q) ↦ L♮_r(p, q)` is continuous on `[0,T] × Phase²`. -/
theorem Lsharp_joint_continuousOn (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) :
    ContinuousOn (fun q : ℝ × (Phase d × Phase d) =>
      Lsharp K χ r₀ M N δ H α (f q.1) q.2.1 q.2.2) (Icc 0 T ×ˢ univ) :=
  (Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α (E := Phase d × Phase d)
    (IsParamC1On.of_contDiff contDiff_fst) (IsParamC1On.of_contDiff contDiff_snd)).1

/-- `L♮_r` is `2B`-Lipschitz in its first point, `B` a Lipschitz bound of `K♮`. -/
theorem Lsharp_lip_fst {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α : ℝ}
    {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ) {B : ℝ}
    (hB : ∀ p q : Phase d × Phase d,
      ‖Ksharp K χ r₀ M N δ H α p.1 p.2‖ ≤ B ∧
      ‖Ksharp K χ r₀ M N δ H α p.1 p.2 - Ksharp K χ r₀ M N δ H α q.1 q.2‖ ≤ B * ‖p - q‖)
    (hKc : Continuous fun p : Phase d × Phase d => Ksharp K χ r₀ M N δ H α p.1 p.2)
    {r : ℝ} (hr : r ∈ Icc 0 T) (p p' q : Phase d) :
    ‖Lsharp K χ r₀ M N δ H α (f r) p q - Lsharp K χ r₀ M N δ H α (f r) p' q‖ ≤
      2 * B * ‖p - p'‖ := by
  have hfi : Integrable (f r) := f_integrable hf₀ hsol hr
  have hnorm : ∀ y : Phase d, ‖((p, y) : Phase d × Phase d) - (p', y)‖ = ‖p - p'‖ := fun y => by
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, norm_nonneg, max_eq_left]
  have hKl : ∀ y, ‖Ksharp K χ r₀ M N δ H α p y - Ksharp K χ r₀ M N δ H α p' y‖ ≤
      B * ‖p - p'‖ := fun y => by
    have := (hB (p, y) (p', y)).2
    rwa [hnorm y] at this
  have hint : ∀ c : Phase d, Integrable fun y => f r y • Ksharp K χ r₀ M N δ H α c y := fun c =>
    hfi.smul_of_top_left (memLp_top_of_bound
      (hKc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable B
      (Eventually.of_forall fun y => (hB (c, y) (c, y)).1))
  have hm : ‖(∫ y, f r y • Ksharp K χ r₀ M N δ H α p y) -
      ∫ y, f r y • Ksharp K χ r₀ M N δ H α p' y‖ ≤ B * ‖p - p'‖ := by
    rw [← integral_sub (hint p) (hint p')]
    refine (norm_integral_le_of_norm_le (hfi.mul_const (B * ‖p - p'‖))
      (Eventually.of_forall fun y => ?_)).trans ?_
    · show ‖f r y • Ksharp K χ r₀ M N δ H α p y - f r y • Ksharp K χ r₀ M N δ H α p' y‖ ≤
        f r y * (B * ‖p - p'‖)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hsol.nonneg r hr y)]
      exact mul_le_mul_of_nonneg_left (hKl y) (hsol.nonneg r hr y)
    · rw [integral_mul_const, integral_f_one hf₀ hsol hr, one_mul]
  unfold Lsharp
  calc ‖Ksharp K χ r₀ M N δ H α p q - (∫ y, f r y • Ksharp K χ r₀ M N δ H α p y) -
        (Ksharp K χ r₀ M N δ H α p' q - ∫ y, f r y • Ksharp K χ r₀ M N δ H α p' y)‖
      = ‖(Ksharp K χ r₀ M N δ H α p q - Ksharp K χ r₀ M N δ H α p' q) -
        ((∫ y, f r y • Ksharp K χ r₀ M N δ H α p y) -
          ∫ y, f r y • Ksharp K χ r₀ M N δ H α p' y)‖ := by congr 1; abel
    _ ≤ B * ‖p - p'‖ + B * ‖p - p'‖ := (norm_sub_le _ _).trans (add_le_add (hKl q) hm)
    _ = 2 * B * ‖p - p'‖ := by ring

/-- Continuity of `p ↦ ∫_a^t M_r(p) L♮_r(A_r(p), B_r(p)) dr` for jointly continuous `M, A, B`
and `0 ≤ a ≤ t ≤ T` (the integrand is read on `[0,T]` only). -/
theorem pint_continuous (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (htT : t ≤ T) {V : Type*} [TopologicalSpace V] {Mf : ℝ → V → (Pos d →L[ℝ] Pos d)}
    (hMc : Continuous fun q : ℝ × V => Mf q.1 q.2) {A B : ℝ → V → Phase d}
    (hA : Continuous fun q : ℝ × V => A q.1 q.2) (hB : Continuous fun q : ℝ × V => B q.1 q.2) :
    Continuous fun p : V => ∫ r in a..t, Mf r p (Lsharp K χ r₀ M N δ H α (f r) (A r p) (B r p)) := by
  have hT : 0 ≤ T := ha.trans (hat.trans htT)
  set c : ℝ → ℝ := fun r => max 0 (min r T) with hc
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm : ∀ r, c r ∈ Icc (0 : ℝ) T := fun r =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hcid : ∀ r ∈ Icc (0 : ℝ) T, c r = r := fun r hr => by
    simp only [hc, min_eq_left hr.2, max_eq_right hr.1]
  have hLc := Lsharp_joint_continuousOn hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α
  have hsw : Continuous fun q : V × ℝ => (q.2, q.1) := continuous_snd.prodMk continuous_fst
  have hgm : Continuous fun q : V × ℝ => (c q.2, (A q.2 q.1, B q.2 q.1)) :=
    (hcc.comp continuous_snd).prodMk ((hA.comp hsw).prodMk (hB.comp hsw))
  have h1 : Continuous fun q : V × ℝ =>
      Lsharp K χ r₀ M N δ H α (f (c q.2)) (A q.2 q.1) (B q.2 q.1) :=
    (hLc.comp_continuous hgm fun q => ⟨hcm _, mem_univ _⟩).congr fun q => by
      simp only [Function.comp_apply]
  have hG : Continuous fun q : V × ℝ =>
      Mf q.2 q.1 (Lsharp K χ r₀ M N δ H α (f (c q.2)) (A q.2 q.1) (B q.2 q.1)) :=
    (hMc.comp hsw).clm_apply h1
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (p : V) (r : ℝ) =>
      Mf r p (Lsharp K χ r₀ M N δ H α (f (c r)) (A r p) (B r p))) hG a t
  refine h.congr fun p => intervalIntegral.integral_congr fun r hr => ?_
  have hr' : r ∈ Icc (0 : ℝ) T := by
    rw [uIcc_of_le hat] at hr
    exact Icc_subset_Icc ha htT hr
  simp only [hcid r hr']

/-- The flow is uniformly Lipschitz in the velocity of its argument. -/
theorem flowAt_lip_vel (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r t : ℝ) (x v v' : Pos d),
      ‖flowAt Zf r t (x, v) - flowAt Zf r t (x, v')‖ ≤ L * ‖v - v'‖ := by
  obtain ⟨hD, -, -, L, hL⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨L, (norm_nonneg _).trans (hL 0 0 0), fun r t x v v' => ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := flowAt Zf r t)
    (fun z _ => (hD r t z).differentiableAt) (fun z _ => hL r t z) (mem_univ (x, v'))
    (mem_univ (x, v))
  have hn : ‖((x, v) : Phase d) - (x, v')‖ = ‖v - v'‖ := by
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, norm_nonneg, max_eq_right]
  rwa [hn] at h

/-- Generic derivative form of the mean zero: for `P_x(z) = ∫_a^t M_r(x) L♮_r(A_r(x), Z_{r,t} z) dr`
with `M` bounded and Lipschitz and `A` Lipschitz in `x` on `[a,t]`, `∫ f_t ∂_x P(x₀, ·) = 0`
whenever `P(·, z)` is differentiable at `x₀` for a.e. `z`. -/
theorem fderiv_mean_zero_gen (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    {Mf : ℝ → Pos d → (Pos d →L[ℝ] Pos d)} (hMc : Continuous fun q : ℝ × Pos d => Mf q.1 q.2)
    {A : ℝ → Pos d → Phase d} (hAc : Continuous fun q : ℝ × Pos d => A q.1 q.2)
    {Cm Lm La : ℝ} (hCm : 0 ≤ Cm) (hLm : 0 ≤ Lm) (hLa : 0 ≤ La)
    (hMb : ∀ r ∈ Icc a t, ∀ x, ‖Mf r x‖ ≤ Cm)
    (hMl : ∀ r ∈ Icc a t, ∀ x x', ‖Mf r x - Mf r x'‖ ≤ Lm * ‖x - x'‖)
    (hAl : ∀ r ∈ Icc a t, ∀ x x', ‖A r x - A r x'‖ ≤ La * ‖x - x'‖) {x₀ : Pos d}
    (hdiff : ∀ᵐ z, DifferentiableAt ℝ (fun x => ∫ r in a..t,
      Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))) x₀) :
    ∫ z, f t z • fderiv ℝ (fun x => ∫ r in a..t,
      Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))) x₀ = 0 := by
  have hsub : Icc a t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha htT
  have ht : t ∈ Icc (0 : ℝ) T := hsub (right_mem_Icc.2 hat)
  obtain ⟨B, hB0, hB⟩ := Ksharp_bdd_lip hd hs hK2 hKb hχ hr₀ hM N δ H α
  have hB' : ∀ p q : Phase d, ‖Ksharp K χ r₀ M N δ H α p q‖ ≤ B := fun p q =>
    (hB (p, q) (p, q)).1
  have hKc : Continuous fun p : Phase d × Phase d => Ksharp K χ r₀ M N δ H α p.1 p.2 :=
    (Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).continuous
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfi : Integrable (f t) := f_integrable hf₀ hsol ht
  have hLc := Lsharp_joint_continuousOn hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α
  have hPc : Continuous fun q : Phase d × Pos d => ∫ r in a..t,
      Mf r q.2 (Lsharp K χ r₀ M N δ H α (f r) (A r q.2) (flowAt Zf r t q.1)) :=
    pint_continuous hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α ha hat htT (V := Phase d × Pos d)
      (Mf := fun r q => Mf r q.2) (A := fun r q => A r q.2) (B := fun r q => flowAt Zf r t q.1)
      (hMc.comp' (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      (hAc.comp' (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      (hfl.comp' (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_fst.comp continuous_snd))))
  have hii : ∀ x z, IntervalIntegrable (fun r =>
      Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))) volume a t := by
    intro x z
    refine ContinuousOn.intervalIntegrable_of_Icc hat ?_
    have hg : Continuous fun r : ℝ => (r, (A r x, flowAt Zf r t z)) :=
      continuous_id.prodMk ((hAc.comp' (continuous_id.prodMk continuous_const)).prodMk
        (hfl.comp' (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
    have h1 : ContinuousOn (fun r =>
        Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z)) (Icc a t) :=
      (hLc.comp hg.continuousOn fun r hr => ⟨hsub hr, mem_univ _⟩).congr fun r _ => by
        simp only [Function.comp_apply]
    have h2 : ContinuousOn (fun r => Mf r x) (Icc a t) :=
      (hMc.comp' (continuous_id.prodMk continuous_const)).continuousOn
    exact h2.clm_apply h1
  have hLb : ∀ r ∈ Icc a t, ∀ p q, ‖Lsharp K χ r₀ M N δ H α (f r) p q‖ ≤ 2 * B := fun r hr p q =>
    Lsharp_norm_le_two hf₀ hsol hB' (hsub hr) p q
  have hLl : ∀ r ∈ Icc a t, ∀ p p' q, ‖Lsharp K χ r₀ M N δ H α (f r) p q -
      Lsharp K χ r₀ M N δ H α (f r) p' q‖ ≤ 2 * B * ‖p - p'‖ := fun r hr p p' q =>
    Lsharp_lip_fst hf₀ hsol hB hKc (hsub hr) p p' q
  have hIoc : ∀ r ∈ Ι a t, r ∈ Icc a t := fun r hr => by
    have := uIoc_subset_uIcc hr
    rwa [uIcc_of_le hat] at this
  have hta : |t - a| = t - a := abs_of_nonneg (sub_nonneg.2 hat)
  have hta0 : 0 ≤ t - a := sub_nonneg.2 hat
  set C : ℝ := (Cm + Lm + Cm * La) * (2 * B) * (t - a) with hC
  have hbd : ∀ x z, ‖∫ r in a..t,
      Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))‖ ≤ C := by
    intro x z
    have hpt : ∀ r ∈ Ι a t, ‖Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))‖ ≤
        Cm * (2 * B) := fun r hr =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hMb r (hIoc r hr) x) (hLb r (hIoc r hr) _ _) (norm_nonneg _) hCm)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [hta, hC]
    have : 0 ≤ (Lm + Cm * La) * (2 * B) * (t - a) := by positivity
    nlinarith
  have hlip : ∀ z x x', ‖(∫ r in a..t,
      Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))) -
      ∫ r in a..t, Mf r x' (Lsharp K χ r₀ M N δ H α (f r) (A r x') (flowAt Zf r t z))‖ ≤
      C * ‖x - x'‖ := by
    intro z x x'
    rw [← intervalIntegral.integral_sub (hii x z) (hii x' z)]
    have hpt : ∀ r ∈ Ι a t,
        ‖Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z)) -
          Mf r x' (Lsharp K χ r₀ M N δ H α (f r) (A r x') (flowAt Zf r t z))‖ ≤
        (Lm * (2 * B) + Cm * (2 * B * La)) * ‖x - x'‖ := by
      intro r hr
      have hr' := hIoc r hr
      set L1 := Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z)
      set L2 := Lsharp K χ r₀ M N δ H α (f r) (A r x') (flowAt Zf r t z)
      have e : Mf r x L1 - Mf r x' L2 = (Mf r x - Mf r x') L1 + Mf r x' (L1 - L2) := by
        rw [ContinuousLinearMap.sub_apply, map_sub]; abel
      rw [e]
      have h1 : ‖(Mf r x - Mf r x') L1‖ ≤ Lm * ‖x - x'‖ * (2 * B) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hMl r hr' x x') (hLb r hr' _ _) (norm_nonneg _) (by positivity))
      have h2 : ‖Mf r x' (L1 - L2)‖ ≤ Cm * (2 * B * (La * ‖x - x'‖)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hMb r hr' x') ((hLl r hr' _ _ _).trans
            (mul_le_mul_of_nonneg_left (hAl r hr' x x') (by positivity))) (norm_nonneg _) hCm)
      calc _ ≤ ‖(Mf r x - Mf r x') L1‖ + ‖Mf r x' (L1 - L2)‖ := norm_add_le _ _
        _ ≤ Lm * ‖x - x'‖ * (2 * B) + Cm * (2 * B * (La * ‖x - x'‖)) := add_le_add h1 h2
        _ = (Lm * (2 * B) + Cm * (2 * B * La)) * ‖x - x'‖ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [hta, hC]
    have hx : 0 ≤ ‖x - x'‖ := norm_nonneg _
    have : 0 ≤ Cm * (2 * B) * (t - a) * ‖x - x'‖ := by positivity
    nlinarith
  have hD : AEStronglyMeasurable (fun z => fderiv ℝ (fun x => ∫ r in a..t,
      Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))) x₀) volume := by
    have hm := measurable_fderiv_with_param ℝ (f := fun (z : Phase d) (x : Pos d) =>
      ∫ r in a..t, Mf r x (Lsharp K χ r₀ M N δ H α (f r) (A r x) (flowAt Zf r t z))) hPc
    exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine integral_fderiv_eq_zero_of_lip (μ := volume) (g := f t) hfi (C := C)
    (fun x => ?_) (fun x => ?_) hbd (fun z x x' => hlip z x x') hD hdiff
  · exact mean_zero_gen hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N δ H α ha hat htT
      (Mf := fun r => Mf r x) (hMc.comp' (continuous_id.prodMk continuous_const))
      (A := fun r => A r x) (hAc.comp' (continuous_id.prodMk continuous_const))
  · exact (hPc.comp' (continuous_id.prodMk continuous_const)).aestronglyMeasurable

/-- Second range: `x ↦ P_{ik}((x_i, x), z)` is differentiable everywhere (`H > 0`, `t ∈ [0,T]`). -/
theorem PikU_differentiableAt_fst (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ : ℝ) {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x₁ : Pos d) (z : Phase d) (x₀ : Pos d) :
    DifferentiableAt ℝ (fun x => PikU K χ r₀ M N δ H α f Zf t (x₁, x) z) x₀ := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfp := flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t
  have h1 : IsParamC1On (Icc 0 (T : ℝ)) fun r (x : Pos d) => flowAt Zf r t (x₁, x) :=
    hfp.comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have hzc : Continuous fun r : ℝ => flowAt Zf r t z :=
    hfl.comp' (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have h2 : IsParamC1On (Icc 0 (T : ℝ)) fun r (_ : Pos d) => flowAt Zf r t z :=
    IsParamC1On.const hzc.continuousOn
  have hL := Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α h1 h2
  have hc : ContinuousOn (fun r : ℝ => 1 - (t - r) / H) (Icc 0 (T : ℝ)) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).div_const H)).continuousOn
  have hΨ := IsParamC1On.smul_time hc hL
  have hab : uIcc (max (t - H) 0) t ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le (max_le (by linarith) ht.1)]
    exact Icc_subset_Icc (le_max_right _ _) ht.2
  exact (hΨ.hasFDerivAt_integral hab x₀).differentiableAt

/-- Second range, derivative form of the mean zero: `∫ f_t(z) ∂_{v_i} P_{ik}(z_i, z) dz = 0` for
every `z_i` (`H > 0`, `t ∈ [0,T]`). -/
theorem PikU_fderiv_mean_zero (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ : ℝ) {H : ℝ} (hH : 0 < H) (α : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (p : Phase d) :
    ∫ z, f t z • fderiv ℝ (fun x => PikU K χ r₀ M N δ H α f Zf t (p.1, x) z) p.2 = 0 := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨La, hLa, hAl⟩ := flowAt_lip_vel hd hK2 hs hKb hr hw hsol hZ
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hMc : Continuous fun q : ℝ × Pos d =>
      (1 - (t - q.1) / H) • ContinuousLinearMap.id ℝ (Pos d) :=
    (continuous_const.sub ((continuous_const.sub continuous_fst).div_const H)).smul
      continuous_const
  have hAc : Continuous fun q : ℝ × Pos d => flowAt Zf q.1 t (p.1, q.2) :=
    hfl.comp' (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_snd)))
  have hMb : ∀ r ∈ Icc (max (t - H) 0) t, ∀ x : Pos d,
      ‖(1 - (t - r) / H) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ 1 := by
    intro r hr _
    refine (norm_smul_le (1 - (t - r) / H) (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
    rw [Real.norm_eq_abs]
    have h1 : |1 - (t - r) / H| ≤ 1 :=
      abs_one_sub_div_le hH (by linarith [hr.2]) (by linarith [hr.1, le_max_left (t - H) 0])
    exact mul_le_one₀ h1 (norm_nonneg _) (ContinuousLinearMap.norm_id_le)
  have hMl : ∀ r ∈ Icc (max (t - H) 0) t, ∀ x x' : Pos d,
      ‖(1 - (t - r) / H) • ContinuousLinearMap.id ℝ (Pos d) -
        (1 - (t - r) / H) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ 0 * ‖x - x'‖ := by
    intro r _ x x'; simp
  have hdiff : ∀ᵐ z, DifferentiableAt ℝ (fun x => ∫ r in (max (t - H) 0)..t,
      ((1 - (t - r) / H) • ContinuousLinearMap.id ℝ (Pos d))
        (Lsharp K χ r₀ M N δ H α (f r) (flowAt Zf r t (p.1, x)) (flowAt Zf r t z))) p.2 := by
    refine ae_of_all _ fun z => ?_
    have := PikU_differentiableAt_fst hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N δ hH.le α ht
      p.1 z p.2
    simpa only [PikU, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using this
  have h := fderiv_mean_zero_gen hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N δ H α
    (le_max_right _ _) hat ht.2 (Mf := fun r _ => (1 - (t - r) / H) • ContinuousLinearMap.id ℝ (Pos d))
    hMc (A := fun r x => flowAt Zf r t (p.1, x)) hAc zero_le_one le_rfl hLa hMb hMl
    (fun r _ x x' => hAl r t p.1 x x') hdiff
  simpa only [PikU, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using h

/-- Third range, derivative form of the mean zero: `∫ f_t(z) ∂_{v_i} P_{ik}(z_i, z) dz = 0` at every
`z_i` where `x ↦ P_{ik}((x_i, x), z)` is differentiable at `v_i` for a.e. `z` (`0 ≤ u ≤ t ≤ T`). -/
theorem PikE_fderiv_mean_zero (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) (p : Phase d)
    (hdiff : ∀ᵐ z, DifferentiableAt ℝ (fun x => PikE K χ r₀ M N δ H α f Zf t u (p.1, x) z) p.2) :
    ∫ z, f t z • fderiv ℝ (fun x => PikE K χ r₀ M N δ H α f Zf t u (p.1, x) z) p.2 = 0 := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨La, hLa, hAl⟩ := flowAt_lip_vel hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hJ, Lj, Λ, hLj, hΛ, hJb, hJl⟩ := velJacAt_props hd hK2 hs hKb hr hw hsol hZ u
  have hAc : Continuous fun q : ℝ × Pos d => flowAt Zf q.1 t (p.1, q.2) :=
    hfl.comp' (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_snd)))
  have hJ' : Continuous fun q : ℝ × Pos d => velJacAt Zf u q.1 (flowAt Zf q.1 t (p.1, q.2)) :=
    hJ.comp' (continuous_fst.prodMk hAc)
  have hMc : Continuous fun q : ℝ × Pos d =>
      (-(t - u)⁻¹) • velJacAt Zf u q.1 (flowAt Zf q.1 t (p.1, q.2)) :=
    hJ'.const_smul (-(t - u)⁻¹)
  have hMb : ∀ r ∈ Icc u t, ∀ x : Pos d,
      ‖(-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t (p.1, x))‖ ≤ |(t - u)⁻¹| * Lj := by
    intro r _ x
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left (hJb _ _) (abs_nonneg _)
  have hMl : ∀ r ∈ Icc u t, ∀ x x' : Pos d,
      ‖(-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t (p.1, x)) -
        (-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t (p.1, x'))‖ ≤
        (|(t - u)⁻¹| * (Λ * La)) * ‖x - x'‖ := by
    intro r _ x x'
    have e : (-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t (p.1, x)) -
        (-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t (p.1, x')) =
        (-(t - u)⁻¹) • (velJacAt Zf u r (flowAt Zf r t (p.1, x)) -
          velJacAt Zf u r (flowAt Zf r t (p.1, x'))) := (smul_sub _ _ _).symm
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (hJl _ _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hAl r t p.1 x x') hΛ
  exact fderiv_mean_zero_gen hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N δ H α hu hut htT
    (Mf := fun r x => (-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t (p.1, x))) hMc
    (A := fun r x => flowAt Zf r t (p.1, x)) hAc (by positivity) (by positivity) hLa hMb hMl
    (fun r _ x x' => hAl r t p.1 x x') hdiff

end KineticRiesz.Impl.LaneC.LemFieldderAux
