module

public import KineticRiesz.Impl.LaneC.LemFieldderMaj
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Impl.LaneA.CharFlow

/-!
# lem:fieldder, mean zero: `E_k P_{ik} = 0` (l.2318-2319)

"Since the subtracted mean is evaluated against the transported source law, `E_k P_{ik} = 0`
identically in the target." Consumer: steps A2/A3 of lem:fieldder (l.2318-2374), through the
derivative form `E_k ∂_{v_i} P_{ik} = 0`.

Route: `Z_{w,t}(Φ_t z) = Φ_w z` (ODE uniqueness), so `∫ f_t G(Z_{w,t} ·) = ∫ f_w G`; `∫ f_w = 1`, so
`∫ f_w(y) L♮_w(a, y) dy = 0`; Fubini in `(z, w)` (`L♮` is bounded, `f_t` integrable).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open scoped NNReal Interval

variable {d : ℕ}

/-- The self-consistent force is Lipschitz, uniformly in `r ∈ [0,T]`. -/
theorem force_lip_unif (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ L : ℝ≥0, ∀ r ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f r)) := by
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  refine ⟨C, fun r hr' => ?_⟩
  obtain ⟨h1, h2, -⟩ := hC r hr'
  exact lipschitzWith_of_nnnorm_fderiv_le (h1.differentiable one_ne_zero) fun x => by
    have := (h2 x).2; exact_mod_cast this

/-- Generic form: for a Lipschitz phase field `(p.2, F_r(p.1))`, the two-time flow `Z_{a,t}`
maps `Φ_t z` to `Φ_a z` (ODE uniqueness through time `t`). -/
theorem twoTime_comp_gen {T : ℝ≥0} {F : ℝ → Pos d → Pos d} {L : ℝ≥0}
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (F t))
    {Φ : ℝ → Phase d → Phase d}
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, F t (Φ t z).1) (Icc 0 T) t)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : ∀ t : Icc (0 : ℝ) T, ∀ z : Phase d, Z t t z = z ∧
      ∀ u : Icc (0 : ℝ) T, HasDerivWithinAt (fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t z)
        ((Z u t z).2, F u (Z u t z).1) (Icc 0 (T : ℝ)) u)
    (t : Icc (0 : ℝ) T) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) T) (z : Phase d) :
    Z (projIcc 0 (T : ℝ) T.2 a) t (Φ t z) = Φ a z := by
  set V : ℝ → Phase d → Phase d := fun u p => (p.2, F u p.1) with hV
  have hVL : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith (max 1 L) (V u) := fun u hu =>
    KineticRiesz.LaneA.phaseField_lipschitz (hLip u hu)
  have hZpath : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t (Φ t z))
        (V r ((fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t (Φ t z)) r)) (Icc 0 T) r := by
    intro r hr
    have := (hZ t (Φ t z)).2 ⟨r, hr⟩
    have hp : projIcc 0 (T : ℝ) T.2 r = ⟨r, hr⟩ := projIcc_of_mem T.2 hr
    simp only [hV, hp]
    exact this
  have hΦpath : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => Φ u z) (V r ((fun u => Φ u z) r)) (Icc 0 T) r :=
    fun r hr => hΦ z r hr
  have ht : projIcc 0 (T : ℝ) T.2 t = t := projIcc_val T.2 t
  have heq := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.ode_eqOn hVL hZpath hΦpath t.2
    (by simp only [ht, (hZ t _).1])
  exact heq ha

/-- `Z_{a,t}(Φ_t z) = Φ_a z` for `a, t ∈ [0,T]`. -/
theorem flowAt_comp_phi (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (z : Phase d) :
    flowAt Zf a t (Φ t z) = Φ a z := by
  obtain ⟨L, hL⟩ := force_lip_unif hd hK2 hs hKb hr hw hsol
  have hpt : projIcc 0 (T : ℝ) T.2 t = ⟨t, ht⟩ := projIcc_of_mem T.2 ht
  have h := twoTime_comp_gen (F := fun r => vlasovForce K (f r)) hL hsol.flow_ode hZ ⟨t, ht⟩ a ha z
  unfold flowAt
  rw [hpt]
  exact h

/-- Transport between two times: `∫ f_t G(Z_{a,t} ·) = ∫ f_a G` for `a, t ∈ [0,T]`. -/
theorem integral_flowAt_eq (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Phase d → E} (hG : Continuous G) :
    ∫ y, f t y • G (flowAt Zf a t y) = ∫ y, f a y • G y := by
  obtain ⟨-, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfc : Continuous (flowAt Zf a t) :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have h1 : ∫ y, f t y • G (flowAt Zf a t y) = ∫ y, f₀ y • G (flowAt Zf a t (Φ t y)) :=
    integral_f_eq_comp hf₀ hsol ht (hG.comp hfc)
  have h2 : ∫ y, f a y • G y = ∫ y, f₀ y • G (Φ a y) := integral_f_eq_comp hf₀ hsol ha hG
  rw [h1, h2]
  congr 1
  funext y
  rw [flowAt_comp_phi hd hK2 hs hKb hr hw hsol hZ ha ht y]

/-- Unit mass: `∫ f_a = 1` for `a ∈ [0,T]`. -/
theorem integral_f_one {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {a : ℝ} (ha : a ∈ Icc 0 T) :
    ∫ y, f a y = 1 := by
  have h := integral_f_eq_comp (E := ℝ) (G := fun _ => (1 : ℝ)) hf₀ hsol ha continuous_const
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  exact hf₀.1.2.2

/-- `y ↦ L♮_a(p, y)` is continuous. -/
theorem Lsharp_continuous_snd {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ)
    (g : Phase d → ℝ) (p : Phase d) :
    Continuous fun y => Lsharp K χ r₀ M N δ H α g p y := by
  have hKc : Continuous fun y => Ksharp K χ r₀ M N δ H α p y :=
    (Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact hKc.sub continuous_const

/-- `‖L♮_a‖ ≤ 2B` for `a ∈ [0,T]`, `B` a bound of `K♮`. -/
theorem Lsharp_norm_le_two {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M N δ H α : ℝ}
    {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ) {B : ℝ}
    (hB : ∀ p q : Phase d, ‖Ksharp K χ r₀ M N δ H α p q‖ ≤ B) {a : ℝ} (ha : a ∈ Icc 0 T)
    (p q : Phase d) :
    ‖Lsharp K χ r₀ M N δ H α (f a) p q‖ ≤ 2 * B := by
  have hfi : Integrable (f a) := f_integrable hf₀ hsol ha
  have hm := mean_norm_le (K := K) (χ := χ) (r₀ := r₀) (M := M) (N := N) (δ := δ) (H := H)
    (α := α) (hsol.nonneg a ha) p (Y := fun _ => B) (fun y => hB p y) (hfi.mul_const B)
  rw [integral_mul_const, integral_f_one hf₀ hsol ha, one_mul] at hm
  unfold Lsharp
  calc ‖Ksharp K χ r₀ M N δ H α p q - ∫ y, f a y • Ksharp K χ r₀ M N δ H α p y‖
      ≤ ‖Ksharp K χ r₀ M N δ H α p q‖ + ‖∫ y, f a y • Ksharp K χ r₀ M N δ H α p y‖ :=
        norm_sub_le _ _
    _ ≤ B + B := add_le_add (hB p q) hm
    _ = 2 * B := by ring

/-- The subtracted mean is centered: `∫ f_a(y) L♮_a(p, y) dy = 0` for `a ∈ [0,T]`. -/
theorem Lsharp_mean_zero (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {w f₀ : Phase d → ℝ} {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) {a : ℝ} (ha : a ∈ Icc 0 T)
    (p : Phase d) :
    ∫ y, f a y • Lsharp K χ r₀ M N δ H α (f a) p y = 0 := by
  obtain ⟨B, -, hB⟩ := Ksharp_bdd_lip hd hs hK2 hKb hχ hr₀ hM N δ H α
  have hfi : Integrable (f a) := f_integrable hf₀ hsol ha
  have hKc : Continuous fun y => Ksharp K χ r₀ M N δ H α p y :=
    (Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hi : Integrable fun y => f a y • Ksharp K χ r₀ M N δ H α p y :=
    hfi.smul_of_top_left (memLp_top_of_bound hKc.aestronglyMeasurable B
      (Eventually.of_forall fun y => (hB (p, y) (p, y)).1))
  set m : Pos d := ∫ y, f a y • Ksharp K χ r₀ M N δ H α p y with hm
  have e : (fun y => f a y • Lsharp K χ r₀ M N δ H α (f a) p y) =
      fun y => f a y • Ksharp K χ r₀ M N δ H α p y - f a y • m := by
    funext y
    simp only [Lsharp, smul_sub, hm]
  rw [e, integral_sub hi (hfi.smul_const m), integral_smul_const, integral_f_one hf₀ hsol ha,
    one_smul, sub_self]

/-- Generic mean zero: for continuous `M_r` (matrices) and `A_r` (first point), and
`0 ≤ a ≤ t ≤ T`, `∫ f_t(z) ∫_a^t M_r L♮_r(A_r, Z_{r,t} z) dr dz = 0`. -/
theorem mean_zero_gen (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    {Mf : ℝ → Pos d →L[ℝ] Pos d} (hMc : Continuous Mf) {A : ℝ → Phase d} (hA : Continuous A) :
    ∫ z, f t z • ∫ r in a..t,
      Mf r (Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z)) = 0 := by
  have hsub : Icc a t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha htT
  have ht : t ∈ Icc (0 : ℝ) T := hsub (right_mem_Icc.2 hat)
  obtain ⟨B, -, hB⟩ := Ksharp_bdd_lip hd hs hK2 hKb hχ hr₀ hM N δ H α
  have hB' : ∀ p q : Phase d, ‖Ksharp K χ r₀ M N δ H α p q‖ ≤ B := fun p q =>
    (hB (p, q) (p, q)).1
  obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hMc.continuousOn (s := Icc a t))
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hft : Continuous (f t) := (hsol.regular t ht).1.continuous
  have hfi : Integrable (f t) := f_integrable hf₀ hsol ht
  have hLc : ContinuousOn (fun q : ℝ × Phase d =>
      Lsharp K χ r₀ M N δ H α (f q.1) (A q.1) (flowAt Zf q.1 t q.2)) (Icc (0 : ℝ) T ×ˢ univ) :=
    (Lsharp_param hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α
      (IsParamC1On.const (E := Phase d) hA.continuousOn)
      (flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t)).1
  have hFc : ContinuousOn (fun p : Phase d × ℝ => f t p.1 •
      Mf p.2 (Lsharp K χ r₀ M N δ H α (f p.2) (A p.2) (flowAt Zf p.2 t p.1)))
      (univ ×ˢ Icc (0 : ℝ) T) := by
    have h1 : ContinuousOn (fun p : Phase d × ℝ =>
        Lsharp K χ r₀ M N δ H α (f p.2) (A p.2) (flowAt Zf p.2 t p.1)) (univ ×ˢ Icc (0 : ℝ) T) :=
      (hLc.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, mem_univ _⟩)).congr
        fun p _ => by simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    have h2 : Continuous fun p : Phase d × ℝ => f t p.1 := hft.comp' continuous_fst
    have h3 : Continuous fun p : Phase d × ℝ => Mf p.2 := hMc.comp' continuous_snd
    exact h2.continuousOn.smul (h3.continuousOn.clm_apply h1)
  have hμ : (volume : Measure (Phase d)).prod (volume.restrict (Ioc a t)) =
      ((volume : Measure (Phase d)).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioc a t) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hS : MeasurableSet (univ ×ˢ Ioc a t : Set (Phase d × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have : IsFiniteMeasure (volume.restrict (Ioc a t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hgi : Integrable (fun p : Phase d × ℝ => f t p.1 * (CM * (2 * B)))
      ((volume : Measure (Phase d)).prod (volume.restrict (Ioc a t))) :=
    hfi.mul_prod (integrable_const (CM * (2 * B)))
  have hInt : Integrable (fun p : Phase d × ℝ => f t p.1 •
      Mf p.2 (Lsharp K χ r₀ M N δ H α (f p.2) (A p.2) (flowAt Zf p.2 t p.1)))
      ((volume : Measure (Phase d)).prod (volume.restrict (Ioc a t))) := by
    refine hgi.mono' ?_ ?_
    · rw [hμ]
      exact (hFc.mono (prod_mono subset_rfl (Ioc_subset_Icc_self.trans hsub))).aestronglyMeasurable hS
    · rw [hμ]
      refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun p hp => ?_)
      have hp2 : p.2 ∈ Icc a t := Ioc_subset_Icc_self hp.2
      rw [norm_smul, Real.norm_of_nonneg (hsol.nonneg t ht _)]
      refine mul_le_mul_of_nonneg_left ?_ (hsol.nonneg t ht _)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (hCM _ hp2) (Lsharp_norm_le_two hf₀ hsol hB' (hsub hp2) _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (hCM _ hp2))
  have e1 : ∀ z, f t z • ∫ r in a..t,
      Mf r (Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z)) =
      ∫ r in Ioc a t, f t z • Mf r (Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z)) :=
    fun z => by rw [intervalIntegral.integral_of_le hat, ← integral_smul]
  simp only [e1]
  rw [integral_integral_swap hInt]
  have hzero : ∀ r ∈ Ioc a t, ∫ z, f t z •
      Mf r (Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z)) = 0 := by
    intro r hr'
    have hrT : r ∈ Icc (0 : ℝ) T := hsub (Ioc_subset_Icc_self hr')
    have hGc := Lsharp_continuous_snd hχ hK2 hr₀ hM N δ H α (f r) (A r)
    have hfr : Continuous (flowAt Zf r t) :=
      hfl.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hφ : Integrable fun z =>
        f t z • Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z) :=
      hfi.smul_of_top_left (memLp_top_of_bound (hGc.comp hfr).aestronglyMeasurable (2 * B)
        (Eventually.of_forall fun z => Lsharp_norm_le_two hf₀ hsol hB' hrT _ _))
    calc ∫ z, f t z • Mf r (Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z))
        = ∫ z, Mf r (f t z • Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z)) := by
          simp only [map_smul]
      _ = Mf r (∫ z, f t z • Lsharp K χ r₀ M N δ H α (f r) (A r) (flowAt Zf r t z)) :=
          ContinuousLinearMap.integral_comp_comm _ hφ
      _ = Mf r (∫ y, f r y • Lsharp K χ r₀ M N δ H α (f r) (A r) y) := by
          rw [integral_flowAt_eq hd hK2 hs hKb hr hw hf₀ hsol hZ hrT ht hGc]
      _ = 0 := by
          rw [Lsharp_mean_zero hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α hrT (A r), map_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hzero]
  simp

/-- Mean zero in the second range: `∫ f_t(z') P_{ik}(z, z') dz' = 0` (`P_{ik}` the summand of
`U_i^{ij}`). -/
theorem PikU_mean_zero (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ : ℝ) {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (p : Phase d) :
    ∫ z, f t z • PikU K χ r₀ M N δ H α f Zf t p z = 0 := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hA : Continuous fun r => flowAt Zf r t p :=
    hfl.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hMc : Continuous fun r : ℝ => (1 - (t - r) / H) • ContinuousLinearMap.id ℝ (Pos d) :=
    ((continuous_const.sub ((continuous_const.sub continuous_id).div_const H))).smul
      continuous_const
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have h := mean_zero_gen hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N δ H α (le_max_right _ _)
    hat ht.2 hMc hA
  simpa only [PikU, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using h

/-- Mean zero in the third range: `∫ f_t(z') P_{ik}(z, z') dz' = 0` (`P_{ik}` the summand of
`E_i^{ij}(u)/τ`), `0 ≤ u ≤ t ≤ T`. -/
theorem PikE_mean_zero (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) (p : Phase d) :
    ∫ z, f t z • PikE K χ r₀ M N δ H α f Zf t u p z = 0 := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hA : Continuous fun r => flowAt Zf r t p :=
    hfl.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hJ := (velJacAt_props hd hK2 hs hKb hr hw hsol hZ u).1
  have hJ' : Continuous fun r => velJacAt Zf u r (flowAt Zf r t p) :=
    hJ.comp' (continuous_id.prodMk hA)
  have hMc : Continuous fun r => (-(t - u)⁻¹) • velJacAt Zf u r (flowAt Zf r t p) :=
    hJ'.const_smul (-(t - u)⁻¹)
  exact mean_zero_gen hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N δ H α hu hut htT hMc hA

end KineticRiesz.Impl.LaneC.LemFieldderAux
