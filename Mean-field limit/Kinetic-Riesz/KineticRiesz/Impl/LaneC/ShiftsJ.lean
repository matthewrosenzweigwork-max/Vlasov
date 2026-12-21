module

public import KineticRiesz.Impl.LaneC.ShiftsKdiff
public import KineticRiesz.Impl.LaneC.LemFieldderHit
public import KineticRiesz.Impl.LaneC.LemFieldderRow
public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Impl.LaneC.PairFlow

/-!
# S1 (eq:J, l.1880-1923): `shift_J`

Flow tools: comparability of the sheared weights along the two-time flow, the change of variables
`z' ↦ Z_{u,t}(z')` with a uniform Jacobian bound, `∫ J^H ω² ≤ C H²`; the pair-occupation bound
(eq:geo on `k` short windows) giving `J^H/(N-1) ≤ C(1+log N)N^{-δ}`; and the assembly of `shift_J`
(shifts interface v5) from the clause lemmas of `ShiftsPointwise`, `ShiftsWeight`, `ShiftsKdiff`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Comparability of the sheared weights along the flow (l.1922 "comparability of the weights"):
`ω_t²(z') ≤ Cw ω_u²(Z_{u,t} z')` for `u, t ∈ [0,T]`. -/
theorem shearWeight_flowAt_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z' : Phase d,
      shearWeight w t z' ≤ Cw * shearWeight w u (flowAt Zf u t z') := by
  obtain ⟨Cr, hCr0, hCr⟩ := LemFieldderAux.flowAt_row hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, -, ⟨P, hP0, hP⟩⟩ := LemFieldderAux.flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C, hC⟩ := LaneA.weight_local_comparison hw
  set R : ℝ := (T : ℝ) * P + Cr * (T : ℝ) ^ 2 + P with hR
  set n : ℕ := ⌈R⌉₊ + 1 with hn
  refine ⟨Real.exp (C * n), Real.exp_pos _, fun u hu t ht z' => ?_⟩
  set Z := flowAt Zf u t z'
  have hdrift := hP u hu t ht z'
  have hrow := (hCr u hu t ht z').2
  have hut : |u - t| ≤ T := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hu0 : |u| ≤ T := by rw [abs_of_nonneg hu.1]; exact hu.2
  have hnorm : ‖((z'.1 - t • z'.2, z'.2) : Phase d) - (Z.1 - u • Z.2, Z.2)‖ ≤ n := by
    have e1 : z'.1 - t • z'.2 - (Z.1 - u • Z.2) =
        u • (Z.2 - z'.2) - (Z.1 - z'.1 - (u - t) • z'.2) := by
      simp only [smul_sub, sub_smul]; abel
    have b1 : ‖z'.1 - t • z'.2 - (Z.1 - u • Z.2)‖ ≤ T * P + Cr * T ^ 2 := by
      rw [e1]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hrow.trans ?_))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hu0 hdrift (norm_nonneg _) (NNReal.coe_nonneg T)
      · refine mul_le_mul_of_nonneg_left ?_ hCr0
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hut 2
    have b2 : ‖z'.2 - Z.2‖ ≤ P := by rw [norm_sub_rev]; exact hdrift
    have hRn : R ≤ n := by
      rw [hn]; push_cast; linarith [Nat.le_ceil R]
    rw [Prod.mk_sub_mk]
    refine norm_prod_le_iff.2 ⟨b1.trans ?_, b2.trans ?_⟩ <;>
    · refine le_trans ?_ hRn
      have : 0 ≤ (T : ℝ) * P + Cr * (T : ℝ) ^ 2 := by positivity
      rw [hR]; linarith
  unfold shearWeight
  exact LaneA.weight_chain hC (by omega) hnorm

/-- Change of variables along the flow with a uniform constant. -/
theorem lintegral_flowAt_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ Kc : ℝ≥0∞, Kc ≠ ∞ ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ G : Phase d → ℝ≥0∞,
      Measurable G → ∫⁻ z', G (flowAt Zf u t z') ≤ Kc * ∫⁻ z, G z := by
  obtain ⟨hinv, ⟨Lf, hLf⟩, -⟩ := LemFieldderAux.flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨A, hA⟩ := PairFlow.lintegral_comp_le_of_antilipschitz d
  refine ⟨((A * Lf : ℝ≥0) : ℝ≥0∞) ^ (d + d), ENNReal.pow_ne_top ENNReal.coe_ne_top, fun u hu t ht G hG => ?_⟩
  have hanti : AntilipschitzWith Lf (flowAt Zf u t) :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      have := (hLf t u).dist_le_mul (flowAt Zf u t x) (flowAt Zf u t y)
      rwa [hinv u hu t ht, hinv u hu t ht] at this
  exact hA hanti (hLf u t).continuous.measurable hG

theorem continuous_gMaj₂ {N δ H α M r₀ : ℝ} (hM : 0 < M) :
    Continuous fun p : Phase d × Phase d => gMaj N δ H α M r₀ p.1 p.2 := by
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  have : (fun p : Phase d × Phase d => gMaj N δ H α M r₀ p.1 p.2) = fun p => H + ∑ m ∈
      (Finset.range n).filter (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      posMaj ((2 : ℝ) ^ (-(m : ℝ))) (p.1.1 - p.2.1) *
        (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
            fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (p.1.2 - p.2.2) +
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (p.1.2 - p.2.2)) :=
    funext fun p => gMaj_eq_sum N δ H α r₀ hn p.1 p.2
  rw [this]
  refine continuous_const.add (continuous_finset_sum _ fun m _ => ?_)
  refine ((continuous_posMaj _).comp (by fun_prop)).mul
    ((continuous_const.mul ((continuous_fastMaj _).comp (by fun_prop))).add
      (continuous_const.mul ((continuous_bandMaj _).comp (by fun_prop))))

theorem Jmaj_symm (N δ H α M r₀ : ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) (z z' : Phase d) :
    Jmaj N δ H α M r₀ Zf t z z' = Jmaj N δ H α M r₀ Zf t z' z := by
  unfold Jmaj
  exact intervalIntegral.integral_congr fun w _ => gMaj_symm _ _ _ _ _ _ _ _

/-- Generic Tonelli + flow change of variables: for a jointly continuous nonnegative kernel `g` with
`∫⁻ g(y,·) ω_u² ≤ B` uniformly in `u ∈ [0,T]` and `y`,
`∫⁻ (∫_a^t g(Z_{w,t}z, Z_{w,t}z') dw) ω_t²(z') dz' ≤ Cw Kc B (t-a)`. -/
theorem lintegral_timeIntegral_flow_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∃ Kc : ℝ≥0∞, Kc ≠ ∞ ∧ ∀ (g : Phase d → Phase d → ℝ) (B : ℝ≥0∞),
      (∀ y y', 0 ≤ g y y') → Continuous (fun p : Phase d × Phase d => g p.1 p.2) →
      (∀ u ∈ Icc (0 : ℝ) T, ∀ y, ∫⁻ z', ENNReal.ofReal (g y z') *
        ENNReal.ofReal (shearWeight w u z') ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ a : ℝ, 0 ≤ a → a ≤ t → ∀ z : Phase d,
      (Continuous fun z' => ∫ w' in a..t, g (flowAt Zf w' t z) (flowAt Zf w' t z')) ∧
      ∫⁻ z', ENNReal.ofReal ((∫ w' in a..t, g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
        shearWeight w t z') ≤ ENNReal.ofReal Cw * (Kc * B) * ENNReal.ofReal (t - a) := by
  obtain ⟨Cw, hCw, hCwle⟩ := shearWeight_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Kc, hKc, hKcle⟩ := lintegral_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cw, hCw, Kc, hKc, fun g B hg0 hgc hgB t ht a ha0 hat z => ?_⟩
  have hω : Continuous fun z' : Phase d => shearWeight w t z' := by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have hFc : Continuous fun p : Phase d × ℝ => g (flowAt Zf p.2 t z) (flowAt Zf p.2 t p.1) :=
    hgc.comp ((hfc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).prodMk
      (hfc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))))
  have hJc : Continuous fun z' => ∫ w' in a..t, g (flowAt Zf w' t z) (flowAt Zf w' t z') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z' w' => g (flowAt Zf w' t z) (flowAt Zf w' t z')) hFc a t
  refine ⟨hJc, ?_⟩
  have hinner : ∀ w' ∈ Icc a t,
      ∫⁻ z', ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
        ENNReal.ofReal (shearWeight w t z') ≤ ENNReal.ofReal Cw * (Kc * B) := by
    intro w' hw'
    have hw'T : w' ∈ Icc (0 : ℝ) T := ⟨ha0.trans hw'.1, hw'.2.trans ht.2⟩
    have hGm : Measurable fun z'' : Phase d =>
        ENNReal.ofReal (g (flowAt Zf w' t z) z'') * ENNReal.ofReal (shearWeight w w' z'') :=
      (ENNReal.measurable_ofReal.comp
        (hgc.comp (continuous_const.prodMk continuous_id)).measurable).mul
        (measurable_shearWeight hw w')
    calc ∫⁻ z', ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
          ENNReal.ofReal (shearWeight w t z')
        ≤ ∫⁻ z', ENNReal.ofReal Cw * (ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
            ENNReal.ofReal (shearWeight w w' (flowAt Zf w' t z'))) := by
          refine lintegral_mono fun z' => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul hCw.le]
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hCwle w' hw'T t ht z'))
      _ = ENNReal.ofReal Cw * ∫⁻ z', ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
            ENNReal.ofReal (shearWeight w w' (flowAt Zf w' t z')) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Cw * (Kc * ∫⁻ z'', ENNReal.ofReal (g (flowAt Zf w' t z) z'') *
            ENNReal.ofReal (shearWeight w w' z'')) :=
          mul_le_mul' le_rfl (hKcle w' hw'T t ht _ hGm)
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hgB w' hw'T _))
  have hJ : ∀ z', ENNReal.ofReal (∫ w' in a..t, g (flowAt Zf w' t z) (flowAt Zf w' t z')) =
      ∫⁻ w' in Ioc a t, ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) := fun z' => by
    rw [intervalIntegral.integral_of_le hat]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun w' => hg0 _ _)
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (hFc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hJ0 : ∀ z', 0 ≤ ∫ w' in a..t, g (flowAt Zf w' t z) (flowAt Zf w' t z') := fun z' =>
    intervalIntegral.integral_nonneg hat fun w' _ => hg0 _ _
  have hmeas : AEMeasurable (Function.uncurry fun (z' : Phase d) (w' : ℝ) =>
      ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
        ENNReal.ofReal (shearWeight w t z'))
      ((volume : Measure (Phase d)).prod (volume.restrict (Ioc a t))) :=
    ((ENNReal.measurable_ofReal.comp hFc.measurable).mul
      (ENNReal.measurable_ofReal.comp (hω.comp continuous_fst).measurable)).aemeasurable
  calc ∫⁻ z', ENNReal.ofReal ((∫ w' in a..t, g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
        shearWeight w t z')
      = ∫⁻ z', ∫⁻ w' in Ioc a t, ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
          ENNReal.ofReal (shearWeight w t z') := by
        refine lintegral_congr fun z' => ?_
        rw [ENNReal.ofReal_mul (hJ0 z'), hJ z', lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ w' in Ioc a t, ∫⁻ z', ENNReal.ofReal (g (flowAt Zf w' t z) (flowAt Zf w' t z')) *
          ENNReal.ofReal (shearWeight w t z') := lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ _ in Ioc a t, ENNReal.ofReal Cw * (Kc * B) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun w' hw' =>
          hinner w' (Ioc_subset_Icc_self hw'))
    _ = ENNReal.ofReal Cw * (Kc * B) * ENNReal.ofReal (t - a) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]

/-- **eq:J, `∫ J^H ω_t² ≤ C H²` (l.1894, l.1920-1923)**, with either point fixed, with integrability. -/
theorem Jmaj_L1_clauses (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (e : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ r₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T,
      (∀ z, Integrable (fun z' => Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z')) ∧
      (∀ z', Integrable (fun z => Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z)) ∧
      (∀ z, ∫ z', Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z' ≤ C * H ^ 2) ∧
      (∀ z', ∫ z, Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z ≤ C * H ^ 2) := by
  obtain ⟨C0, hC0, hg⟩ := lintegral_gMaj_le hd hw e
  obtain ⟨Cw, hCw, Kc, hKc, hT⟩ := lintegral_timeIntegral_flow_le hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cw * Kc.toReal * C0 + 1, by positivity, fun κ K₀ r₀ δ N H M hR t ht => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hta : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hω : Continuous fun z' : Phase d => shearWeight w t z' := by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have key := fun z => hT (gMaj N δ H (alpha d e) M r₀) (ENNReal.ofReal (C0 * H))
    (fun y y' => gMaj_nonneg hN hH.le hM y y') (continuous_gMaj₂ hM)
    (fun u _ y => hg u κ K₀ r₀ δ N H M hR y) t ht _ (le_max_right _ _) hat z
  have hcl : ∀ z, Integrable (fun z' => Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z') ∧
      ∫ z', Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z' ≤
        (Cw * Kc.toReal * C0 + 1) * H ^ 2 := by
    intro z
    obtain ⟨hJc, hJl⟩ := key z
    refine integrable_integral_le (fun z' => mul_nonneg
      (intervalIntegral.integral_nonneg hat fun w' _ => gMaj_nonneg hN hH.le hM _ _) (hw.1 _).le)
      (hJc.mul hω).aestronglyMeasurable (by positivity) (hJl.trans ?_)
    calc ENNReal.ofReal Cw * (Kc * ENNReal.ofReal (C0 * H)) * ENNReal.ofReal (t - max (t - H) 0)
        ≤ ENNReal.ofReal Cw * (Kc * ENNReal.ofReal (C0 * H)) * ENNReal.ofReal H :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hta)
      _ = ENNReal.ofReal (Cw * Kc.toReal * C0 * H ^ 2) := by
          rw [← ENNReal.ofReal_toReal hKc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hCw.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg H])
  refine ⟨fun z => (hcl z).1, fun z' => ?_, fun z => (hcl z).2, fun z' => ?_⟩
  · simpa only [Jmaj_symm _ _ _ _ _ _ Zf t _ z'] using (hcl z').1
  · simpa only [Jmaj_symm _ _ _ _ _ _ Zf t _ z'] using (hcl z').2

end Flow


section Occ

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem ofReal_sum_le_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ S, g i) ≤ ∑ i ∈ S, ENNReal.ofReal (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- Time derivative of the two-time flow in its first argument (the characteristic ODE). -/
theorem flowAt_hasDerivWithinAt
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (z : Phase d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r => flowAt Zf r t z)
      ((flowAt Zf u t z).2, vlasovForce K (f u) (flowAt Zf u t z).1) (Icc 0 T) u := by
  have h := (hZ ⟨t, ht⟩ z).2 ⟨u, hu⟩
  have ht' : projIcc 0 (T : ℝ) T.2 t = ⟨t, ht⟩ := projIcc_of_mem _ ht
  have hu' : projIcc 0 (T : ℝ) T.2 u = ⟨u, hu⟩ := projIcc_of_mem _ hu
  simp only [flowAt, ht', hu']
  exact h

theorem hasDerivWithinAt_phase_fst {g : ℝ → Phase d} {g' : Phase d} {S : Set ℝ} {u : ℝ}
    (h : HasDerivWithinAt g g' S u) : HasDerivWithinAt (fun r => (g r).1) g'.1 S u :=
  (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u h

theorem hasDerivWithinAt_phase_snd {g : ℝ → Phase d} {g' : Phase d} {S : Set ℝ} {u : ℝ}
    (h : HasDerivWithinAt g g' S u) : HasDerivWithinAt (fun r => (g r).2) g'.2 S u :=
  (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u h

/-- **Occupation of a pair (eq:geo, l.1915)** on a window `[a',b'] ⊆ [0,t]` with `Λ(b'-a')² ≤ 1/8`:
the time with relative position `≤ 2r` and relative speed `≥ δ/2` is at most `24 r/δ`. -/
theorem pair_occupation (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (z z' : Phase d) {a' b' : ℝ} (ha' : 0 ≤ a') (hb' : b' ≤ t)
    (hsmall : (Λ : ℝ) * (b' - a') ^ 2 ≤ 1 / 8) {r δL : ℝ} (hδ : 0 < δL) :
    volume {s | s ∈ Icc a' b' ∧ ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * r ∧
      δL / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖} ≤ ENNReal.ofReal (24 * r / δL) := by
  set Y : ℝ → Pos d := fun s => (flowAt Zf s t z).1 - (flowAt Zf s t z').1 with hYd
  set W : ℝ → Pos d := fun s => (flowAt Zf s t z).2 - (flowAt Zf s t z').2 with hWd
  set A : ℝ → Pos d := fun s => vlasovForce K (f s) (flowAt Zf s t z).1 -
    vlasovForce K (f s) (flowAt Zf s t z').1 with hAd
  by_cases hne : ∃ u, u ∈ Icc a' b' ∧ ‖Y u‖ ≤ 2 * r ∧ δL / 2 ≤ ‖W u‖
  swap
  · push Not at hne
    have : {s | s ∈ Icc a' b' ∧ ‖Y s‖ ≤ 2 * r ∧ δL / 2 ≤ ‖W s‖} = ∅ := by
      ext s; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun h1 h2 => hne s h1 h2
    rw [this, measure_empty]; exact bot_le
  obtain ⟨u, hu, hYu, hWu⟩ := hne
  have hsub : Icc a' b' ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha' (hb'.trans ht.2)
  have hder : ∀ (y : Phase d), ∀ s ∈ Icc a' b', HasDerivWithinAt (fun r => flowAt Zf r t y)
      ((flowAt Zf s t y).2, vlasovForce K (f s) (flowAt Zf s t y).1) (Icc a' b') s :=
    fun y s hs => (flowAt_hasDerivWithinAt hZ ht y (hsub hs)).mono hsub
  have hY : ∀ s ∈ Icc a' b', HasDerivWithinAt Y (W s) (Icc a' b') s := fun s hs =>
    (hasDerivWithinAt_phase_fst (hder z s hs)).sub (hasDerivWithinAt_phase_fst (hder z' s hs))
  have hW : ∀ s ∈ Icc a' b', HasDerivWithinAt W (A s) (Icc a' b') s := fun s hs =>
    (hasDerivWithinAt_phase_snd (hder z s hs)).sub (hasDerivWithinAt_phase_snd (hder z' s hs))
  have hA : ∀ s ∈ Icc a' b', ‖A s‖ ≤ (Λ : ℝ) * ‖Y s‖ := fun s hs => by
    have := (hΛ s (hsub hs)).dist_le_mul (flowAt Zf s t z).1 (flowAt Zf s t z').1
    simpa only [dist_eq_norm] using this
  have hWpos : 0 < ‖W u‖ := lt_of_lt_of_le (by positivity) hWu
  obtain ⟨-, hvol⟩ := PairFlow.geo_occupation (Y := Y) (W := W) (A := A) (r := r) (u := u)
    Λ.coe_nonneg hY hW hA hsmall hu hYu hWpos
  have hss : {s | s ∈ Icc a' b' ∧ ‖Y s‖ ≤ 2 * r ∧ δL / 2 ≤ ‖W s‖} ⊆
      {s | s ∈ Icc a' b' ∧ ‖Y s‖ ≤ 2 * r} := fun s hs => ⟨hs.1, hs.2.1⟩
  refine le_trans (measure_mono hss) (hvol.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hr : 0 ≤ r := by have := norm_nonneg (Y u); linarith
  rw [div_le_div_iff₀ hWpos hδ]
  nlinarith

/-- Cover of `[a,t]` by `k` consecutive closed windows of length `(t-a)/k`. -/
theorem Icc_subset_biUnion_windows {a t : ℝ} (hat : a ≤ t) {k : ℕ} (hk : 0 < k) :
    Icc a t ⊆ ⋃ j ∈ Finset.range k,
      Icc (a + j * ((t - a) / k)) (a + (j + 1) * ((t - a) / k)) := by
  intro s hs
  set ℓ := (t - a) / k with hℓ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hℓ0 : 0 ≤ ℓ := div_nonneg (by linarith) hk'.le
  have hkℓ : (k : ℝ) * ℓ = t - a := by rw [hℓ]; field_simp
  simp only [mem_iUnion, Finset.mem_range, mem_Icc]
  rcases hℓ0.eq_or_lt with h0 | hpos
  · refine ⟨0, hk, ?_⟩
    have : t = a := by rw [← h0, mul_zero] at hkℓ; linarith
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, ← h0, one_mul]
    constructor <;> linarith [hs.1, hs.2]
  · set j := min (⌊(s - a) / ℓ⌋₊) (k - 1) with hj
    have hjk : j < k := lt_of_le_of_lt (min_le_right _ _) (by omega)
    refine ⟨j, hjk, ?_, ?_⟩
    · have h1 : (j : ℝ) ≤ (s - a) / ℓ :=
        le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (div_nonneg (by linarith [hs.1])
          hpos.le))
      rw [le_div_iff₀ hpos] at h1; linarith
    · rcases le_total (⌊(s - a) / ℓ⌋₊) (k - 1) with hle | hle
      · have hjf : j = ⌊(s - a) / ℓ⌋₊ := min_eq_left hle
        have h2 := Nat.lt_floor_add_one ((s - a) / ℓ)
        rw [← hjf, div_lt_iff₀ hpos] at h2; linarith
      · have hjf : j = k - 1 := min_eq_right hle
        have : ((j : ℝ) + 1) = k := by rw [hjf]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
        rw [this, hkℓ]; linarith [hs.2]

/-- Occupation over the whole window `[a,t]`, split into `k` short windows. -/
theorem pair_occupation_long (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (z z' : Phase d) {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) {k : ℕ}
    (hk : 0 < k) (hsmall : (Λ : ℝ) * ((t - a) / k) ^ 2 ≤ 1 / 8) {r δL : ℝ} (hδ : 0 < δL) :
    volume {s | s ∈ Icc a t ∧ ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * r ∧
      δL / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖} ≤
      ENNReal.ofReal (k * (24 * r / δL)) := by
  set ℓ := (t - a) / k with hℓ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hℓ0 : 0 ≤ ℓ := div_nonneg (by linarith) hk'.le
  have hkℓ : (k : ℝ) * ℓ = t - a := by rw [hℓ]; field_simp
  have hcover : {s | s ∈ Icc a t ∧ ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * r ∧
      δL / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖} ⊆ ⋃ j ∈ Finset.range k,
      {s | s ∈ Icc (a + j * ℓ) (a + (j + 1) * ℓ) ∧
        ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * r ∧
        δL / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖} := by
    intro s hs
    have := Icc_subset_biUnion_windows hat hk hs.1
    simp only [mem_iUnion] at this ⊢
    obtain ⟨j, hj, hjs⟩ := this
    exact ⟨j, hj, hjs, hs.2⟩
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hr : ∀ j ∈ Finset.range k, volume {s | s ∈ Icc (a + j * ℓ) (a + (j + 1) * ℓ) ∧
      ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * r ∧
      δL / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖} ≤ ENNReal.ofReal (24 * r / δL) := by
    intro j hj
    have hjk : (j : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.1 hj; exact_mod_cast this
    refine pair_occupation hZ hΛ ht z z' (by positivity) ?_ ?_ hδ
    · nlinarith
    · rw [show a + (j + 1) * ℓ - (a + j * ℓ) = ℓ by ring]; exact hsmall
  refine (Finset.sum_le_sum hr).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases h24 : 0 ≤ 24 * r / δL
  · rw [ENNReal.ofReal_mul hk'.le, ENNReal.ofReal_natCast]
  · push Not at h24
    rw [ENNReal.ofReal_of_nonpos h24.le, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hk'.le h24.le), mul_zero]

/-- The per-scale time integral identity: `H L^{-α-1}·k·36L/δ_L + L^{-α}δ_L⁻¹·H = (36k+1)/N^{-1+δ}`. -/
theorem scale_time_eq {L c H : ℝ} (hL : 0 < L) (hc : 0 < c) (hH : 0 < H) (α k : ℝ) :
    H * L ^ (-α - 1) * (k * (24 * (3 * L / 2) / (c * H * L ^ (-α)))) +
      L ^ (-α) * (c * H * L ^ (-α))⁻¹ * H = (36 * k + 1) * c⁻¹ := by
  have hLa : 0 < L ^ (-α) := Real.rpow_pos_of_pos hL _
  rw [Real.rpow_sub_one hL.ne']
  field_simp
  ring

/-- Pointwise majorant of `g` by occupation indicators (l.1912-1916): `posMaj·fastMaj` is at most
the indicator of `{|y| ≤ 3L, |p| ≥ δ_L/2}` and `posMaj·bandMaj ≤ 1`. -/
theorem gMaj_le_occ {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H)
    {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (z₁ z₂ : Phase d) :
    ENNReal.ofReal (gMaj N δ H α M r₀ z₁ z₂) ≤ ENNReal.ofReal H + ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      (ENNReal.ofReal (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) *
          (if ‖z₁.1 - z₂.1‖ ≤ 2 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) ∧
            deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) / 2 ≤ ‖z₁.2 - z₂.2‖ then 1 else 0) +
        ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
          (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹)) := by
  rw [gMaj_eq_sum N δ H α r₀ hn]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  refine (ofReal_sum_le_sum _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
  have hδ : 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := by unfold deltaL; positivity
  set y := z₁.1 - z₂.1
  set p := z₁.2 - z₂.2
  set L := (2 : ℝ) ^ (-(m : ℝ))
  set δL := deltaL N δ H α L
  have hP0 := posMaj_nonneg L y; have hP1 := posMaj_le_one L y
  have hF0 := fastMaj_nonneg δL p; have hF1 := fastMaj_le_one δL p
  have hB0 := bandMaj_nonneg δL p; have hB1 := bandMaj_le_one δL p
  have hc1 : 0 ≤ H * L ^ (-α - 1) := by positivity
  have hc2 : 0 ≤ L ^ (-α) * δL⁻¹ := by positivity
  have hPB : posMaj L y * bandMaj δL p ≤ 1 := by nlinarith
  have hsplit : posMaj L y * (H * L ^ (-α - 1) * fastMaj δL p + L ^ (-α) * δL⁻¹ * bandMaj δL p) ≤
      H * L ^ (-α - 1) * (posMaj L y * fastMaj δL p) + L ^ (-α) * δL⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left hPB hc2]
  refine (ENNReal.ofReal_le_ofReal hsplit).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hc2, ENNReal.ofReal_mul hc1]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  split_ifs with hs
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [posMaj_eq_zero hL (by linarith), zero_mul, ENNReal.ofReal_zero]
    · rw [fastMaj_eq_zero (by positivity) hs.le, mul_zero, ENNReal.ofReal_zero]

/-- Generic window integral of an occupation majorant. -/
theorem lintegral_occ_le {a t H : ℝ} (hta : t - a ≤ H) (S : Finset ℕ) (E : ℕ → Set ℝ)
    (hE : ∀ m, MeasurableSet (E m)) (c b v : ℕ → ℝ≥0∞)
    (hv : ∀ m, volume (E m ∩ Ioc a t) ≤ v m) {G : ℝ → ℝ≥0∞}
    (hG : ∀ s, G s ≤ ENNReal.ofReal H + ∑ m ∈ S, (c m * (E m).indicator 1 s + b m)) :
    ∫⁻ s in Ioc a t, G s ≤
      ENNReal.ofReal H * ENNReal.ofReal H + ∑ m ∈ S, (c m * v m + b m * ENNReal.ofReal H) := by
  have hsplit := lintegral_add_sum (μ := volume.restrict (Ioc a t)) S
    (a := fun _ : ℝ => ENNReal.ofReal H) (X := fun m s => c m * (E m).indicator 1 s)
    (Y := fun m _ => b m) measurable_const
    (fun m => measurable_const.mul (measurable_one.indicator (hE m))) (fun m => measurable_const)
  have hI : volume (Ioc a t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal hta
  refine (lintegral_mono hG).trans ?_
  rw [hsplit]
  refine add_le_add ?_ (Finset.sum_le_sum fun m _ => add_le_add ?_ ?_)
  · rw [lintegral_const, Measure.restrict_apply_univ]; exact mul_le_mul' le_rfl hI
  · rw [lintegral_const_mul _ (measurable_one.indicator (hE m)),
      lintegral_indicator_one (hE m), Measure.restrict_apply (hE m)]
    exact mul_le_mul' le_rfl (hv m)
  · rw [lintegral_const, Measure.restrict_apply_univ]; exact mul_le_mul' le_rfl hI

/-- The time set where a pair at scale `L = 2^{-m}` is close and fast (eq:J occupation set). -/
def occSet (N δ H α : ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ)
    (z z' : Phase d) (m : ℕ) : Set ℝ :=
  {s : ℝ | ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) ∧
    deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖}

theorem measurableSet_occSet (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    (N δ H α t : ℝ) (z z' : Phase d) (m : ℕ) : MeasurableSet (occSet N δ H α Zf t z z' m) := by
  have hXc : ∀ y : Phase d, Continuous fun s : ℝ => flowAt Zf s t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  exact ((isClosed_le (((hXc z).fst.sub (hXc z').fst).norm) continuous_const).inter
    (isClosed_le continuous_const (((hXc z).snd.sub (hXc z').snd).norm))).measurableSet

theorem gMaj_flow_le_occ {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H)
    {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (t : ℝ) (z z' : Phase d) (s : ℝ) :
    ENNReal.ofReal (gMaj N δ H α M r₀ (flowAt Zf s t z) (flowAt Zf s t z')) ≤
      ENNReal.ofReal H + ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
        (ENNReal.ofReal (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) *
            (occSet N δ H α Zf t z z' m).indicator 1 s +
          ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
            (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹)) := by
  have h := gMaj_le_occ (α := α) (δ := δ) (r₀ := r₀) hN hH hn (flowAt Zf s t z) (flowAt Zf s t z')
  have hi : ∀ m : ℕ, (occSet N δ H α Zf t z z' m).indicator (1 : ℝ → ℝ≥0∞) s =
      if ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) ∧
        deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) / 2 ≤
          ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖ then 1 else 0 := fun m => by
    by_cases hs : ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤ 2 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) ∧
        deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) / 2 ≤ ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖
    · rw [if_pos hs, Set.indicator_of_mem (show s ∈ occSet N δ H α Zf t z z' m from hs),
        Pi.one_apply]
    · rw [if_neg hs, Set.indicator_of_notMem (show s ∉ occSet N δ H α Zf t z z' m from hs)]
  simp only [hi]
  exact h

/-- Generic: the interval integral of a continuous nonnegative function as a lintegral. -/
theorem ofReal_intervalIntegral_eq {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ s, 0 ≤ G s) {a t : ℝ}
    (hat : a ≤ t) : ENNReal.ofReal (∫ s in a..t, G s) = ∫⁻ s in Ioc a t, ENNReal.ofReal (G s) := by
  rw [intervalIntegral.integral_of_le hat]
  exact ofReal_integral_eq_lintegral_ofReal
    ((hG.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (ae_of_all _ hG0)

theorem ofReal_Jmaj_eq (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {N δ H α M r₀ t : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) (hat : max (t - H) 0 ≤ t)
    (z z' : Phase d) :
    ENNReal.ofReal (Jmaj N δ H α M r₀ Zf t z z') = ∫⁻ s in Ioc (max (t - H) 0) t,
      ENNReal.ofReal (gMaj N δ H α M r₀ (flowAt Zf s t z) (flowAt Zf s t z')) := by
  have hXc : Continuous fun s : ℝ => (flowAt Zf s t z, flowAt Zf s t z') :=
    (hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).prodMk
      (hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
  have hgc := (continuous_gMaj₂ (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM).comp hXc
  exact ofReal_intervalIntegral_eq (G := (fun p : Phase d × Phase d => gMaj N δ H α M r₀ p.1 p.2) ∘
    fun s : ℝ => (flowAt Zf s t z, flowAt Zf s t z')) hgc
    (fun s => gMaj_nonneg hN hH.le hM _ _) hat

theorem occ_sum_eq {N δ H α : ℝ} (hN : 0 < N) (hH : 0 < H) (k : ℕ) (S : Finset ℕ) :
    ENNReal.ofReal H * ENNReal.ofReal H + ∑ m ∈ S,
      (ENNReal.ofReal (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) *
        ENNReal.ofReal (k * (24 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) /
          deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))) +
        ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
          (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹) * ENNReal.ofReal H) =
      ENNReal.ofReal (H ^ 2 + S.card * ((36 * k + 1) * (N ^ (-1 + δ))⁻¹)) := by
  have hc : 0 < N ^ (-1 + δ) := Real.rpow_pos_of_pos hN _
  have hterm : ∀ m ∈ S, ENNReal.ofReal (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) *
      ENNReal.ofReal (k * (24 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) /
        deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))) +
      ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
        (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹) * ENNReal.ofReal H =
      ENNReal.ofReal ((36 * k + 1) * (N ^ (-1 + δ))⁻¹) := fun m _ => by
    have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
    have hδm : deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) =
        N ^ (-1 + δ) * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) := rfl
    have hδ : 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := by rw [hδm]; positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hδm, scale_time_eq hL hc hH α k]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_mul hH.le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← sq]

/-- **Pointwise `J^H` bound (l.1912-1919)**: `J^H ≤ H² + #S·(36k+1) N^{1-δ}` on windows where the
`k`-fold split is short. -/
theorem Jmaj_le_occ (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M)
    {k : ℕ} (hk : 0 < k) (hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8)
    {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (z z' : Phase d) :
    Jmaj N δ H α M r₀ Zf t z z' ≤ H ^ 2 + ((Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀)).card *
        ((36 * k + 1) * (N ^ (-1 + δ))⁻¹) := by
  have ha0 : 0 ≤ max (t - H) 0 := le_max_right _ _
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hta : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hEvol : ∀ m : ℕ, volume (occSet N δ H α Zf t z z' m ∩ Ioc (max (t - H) 0) t) ≤
      ENNReal.ofReal (k * (24 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) /
        deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))) := fun m => by
    have hδ : 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := by unfold deltaL; positivity
    have hsub : occSet N δ H α Zf t z z' m ∩ Ioc (max (t - H) 0) t ⊆
        {s | s ∈ Icc (max (t - H) 0) t ∧ ‖(flowAt Zf s t z).1 - (flowAt Zf s t z').1‖ ≤
          2 * (3 * (2 : ℝ) ^ (-(m : ℝ)) / 2) ∧ deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) / 2 ≤
            ‖(flowAt Zf s t z).2 - (flowAt Zf s t z').2‖} :=
      fun s hs => ⟨Ioc_subset_Icc_self hs.2, hs.1⟩
    exact le_trans (measure_mono hsub)
      (pair_occupation_long hZ hΛ ht z z' ha0 hat hk hsmall hδ)
  have hint := lintegral_occ_le hta _ _ (measurableSet_occSet hfc N δ H α t z z') _ _ _ hEvol
    (gMaj_flow_le_occ (α := α) (δ := δ) (r₀ := r₀) hN hH hn t z z')
  rw [← ofReal_Jmaj_eq hfc hN hH hM hat z z', occ_sum_eq hN hH k] at hint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hint

/-- Number of active dyadic scales: `#{m : M ≤ 2^{-m}} ≤ K₀⁺ log N / log 2 + 1` when `N^{-K₀} ≤ M`. -/
theorem card_scales_le {N M K₀ r₀ : ℝ} (hN : 1 ≤ N) (hM : N ^ (-K₀) ≤ M) (n : ℕ) :
    (((Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀)).card : ℝ) ≤
      max K₀ 0 / Real.log 2 * Real.log N + 1 := by
  have hN0 : 0 < N := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  set x := max K₀ 0 / Real.log 2 * Real.log N with hx
  have hx0 : 0 ≤ x := by positivity
  have hsub : (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) ⊆
      Finset.range (⌊x⌋₊ + 1) := by
    intro m hm
    have hm2 := (Finset.mem_filter.1 hm).2.1
    have h1 : N ^ (-K₀) ≤ (2 : ℝ) ^ (-(m : ℝ)) := hM.trans hm2
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) h1
    rw [Real.log_rpow hN0, Real.log_rpow (by norm_num)] at h2
    have h3 : (m : ℝ) * Real.log 2 ≤ max K₀ 0 * Real.log N := by
      nlinarith [le_max_left K₀ 0]
    have h4 : (m : ℝ) ≤ x := by
      rw [hx, div_mul_eq_mul_div, le_div_iff₀ hl2]; exact h3
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_floor h4
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [Finset.card_range]; push_cast
  linarith [Nat.floor_le hx0]

/-- **eq:J, `J^H/(N-1) ≤ C(1+log N)N^{-δ}` (l.1912-1919).** -/
theorem Jmaj_div_clause (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (e K₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ r₀ δ N H M : ℝ), 0 ≤ κ → ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase d,
        Jmaj N δ H (alpha d e) M r₀ Zf t z z' / (N - 1) ≤ C * (1 + Real.log N) * N ^ (-δ) := by
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.LaneA.one_add_lt_of_eqRange hr; linarith
  obtain ⟨Λ, -, hΛ, -⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  set k : ℕ := ⌈8 * (Λ : ℝ) * (T : ℝ) ^ 2⌉₊ + 1 with hk
  have hk0 : 0 < k := Nat.succ_pos _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkΛ : 8 * (Λ : ℝ) * (T : ℝ) ^ 2 ≤ k := by
    rw [hk]; push_cast; linarith [Nat.le_ceil (8 * (Λ : ℝ) * (T : ℝ) ^ 2)]
  set A : ℝ := max K₀ 0 / Real.log 2 + 1 with hA
  have hA0 : 0 < A := by
    have : 0 ≤ max K₀ 0 / Real.log 2 := div_nonneg (le_max_right _ _) (Real.log_pos
      (by norm_num)).le
    linarith
  refine ⟨2 * (1 + (36 * k + 1) * A), by positivity, fun κ r₀ δ N H M hκ hR t ht z z' => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := hR.1
  have hN : 0 < N := by linarith
  have hδ0 : 0 < δ := hR.2.2.2.1
  have hδ1 : δ < 1 := hR.2.2.2.2.1
  have hMK : N ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hMK
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  have hHκ : H ≤ N ^ (-κ) := hR.2.2.2.2.2.2.2.1
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  have hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8 := by
    have h0 : 0 ≤ t - max (t - H) 0 := by have := max_le (by linarith : t - H ≤ t) ht.1; linarith
    have h1 : t - max (t - H) 0 ≤ T := by have := le_max_right (t - H) 0; linarith [ht.2]
    have hkpos : (0 : ℝ) < k := by linarith
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hT2 : (t - max (t - H) 0) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [Λ.coe_nonneg, mul_le_mul_of_nonneg_left hT2 Λ.coe_nonneg]
  have hJ := Jmaj_le_occ hZ hfc hΛ ht hN hH hM hk0 hsmall hn z z' (δ := δ) (α := alpha d e)
    (r₀ := r₀)
  have hcard := card_scales_le (r₀ := r₀) (by linarith) hMK n
  set c := ((Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀)).card with hc
  -- arithmetic
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hcA : (c : ℝ) ≤ A * (1 + Real.log N) := by
    have : 0 ≤ max K₀ 0 / Real.log 2 := div_nonneg (le_max_right _ _) (Real.log_pos
      (by norm_num)).le
    rw [hA]; nlinarith
  have hNd : (N ^ (-1 + δ))⁻¹ = N * N ^ (-δ) := by
    rw [← Real.rpow_neg hN.le, neg_add, neg_neg, Real.rpow_add hN, Real.rpow_one]
  have hH1 : H ≤ 1 := hHκ.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by linarith))
  have hNδ : 0 < N ^ (-δ) := Real.rpow_pos_of_pos hN _
  have hNinv : N⁻¹ ≤ N ^ (-δ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hB0 : 0 ≤ H ^ 2 + c * ((36 * k + 1) * (N * N ^ (-δ))) := by positivity
  rw [hNd] at hJ
  have hN1 : 0 < N - 1 := by linarith
  have h2N : (N - 1)⁻¹ ≤ 2 * N⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hN1]; field_simp; linarith
  calc Jmaj N δ H (alpha d e) M r₀ Zf t z z' / (N - 1)
      ≤ (H ^ 2 + c * ((36 * k + 1) * (N * N ^ (-δ)))) * (2 * N⁻¹) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hJ h2N (inv_nonneg.2 hN1.le) hB0
    _ = 2 * (H ^ 2 * N⁻¹) + 2 * (c * (36 * k + 1)) * N ^ (-δ) := by
        field_simp
    _ ≤ 2 * N ^ (-δ) + 2 * (A * (1 + Real.log N) * (36 * k + 1)) * N ^ (-δ) := by
        have h1 : H ^ 2 * N⁻¹ ≤ N ^ (-δ) := by
          have : H ^ 2 ≤ 1 := by nlinarith
          nlinarith [inv_pos.2 hN]
        have h2 : c * (36 * (k : ℝ) + 1) ≤ A * (1 + Real.log N) * (36 * k + 1) :=
          mul_le_mul_of_nonneg_right hcA (by positivity)
        nlinarith
    _ ≤ 2 * (1 + (36 * k + 1) * A) * (1 + Real.log N) * N ^ (-δ) := by
        nlinarith


end Occ

section Assembly

open KineticRiesz.LaneA

/-- **S1 (eq:J, l.1881-1923) and the pointwise majorant claim (l.1880)** — the interface statement
(shifts interface v5), assembled from the clause lemmas. -/
theorem shift_J (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ N H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T,
      -- integrability of every integrand below (so no bound holds by the Bochner convention)
      (∀ z, Integrable (fun z' => gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z')) ∧
      (∀ z', Integrable (fun z => gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z)) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ z, Integrable (fun z' => gMaj N δ H (alpha d e) M r₀ z z' * f u z')) ∧
      (∀ z, Integrable (fun z' =>
        ‖K (z.1 - z'.1) - Ksharp K χ r₀ M N δ H (alpha d e) z z'‖ * shearWeight w t z')) ∧
      (∀ z, Integrable (fun z' => Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z')) ∧
      (∀ z', Integrable (fun z => Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z)) ∧
      -- ∫ g ω² ≤ C H with either point fixed, also against f_u
      (∀ z, ∫ z', gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z' ≤ C * H) ∧
      (∀ z', ∫ z, gMaj N δ H (alpha d e) M r₀ z z' * shearWeight w t z ≤ C * H) ∧
      (∀ u ∈ Icc (0 : ℝ) T, ∀ z, ∫ z', gMaj N δ H (alpha d e) M r₀ z z' * f u z' ≤ C * H) ∧
      -- ∫ |K - K♮| ω² ≤ C M^ρ
      (∀ z, ∫ z', ‖K (z.1 - z'.1) - Ksharp K χ r₀ M N δ H (alpha d e) z z'‖ * shearWeight w t z' ≤
        C * M ^ rho d e) ∧
      -- J^H/(N-1) ≤ C (1 + log N) N^{-δ}
      (∀ z z', Jmaj N δ H (alpha d e) M r₀ Zf t z z' / (N - 1) ≤
        C * (1 + Real.log N) * N ^ (-δ)) ∧
      -- ∫ J^H ω² ≤ C H², in either point
      (∀ z, ∫ z', Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z' ≤ C * H ^ 2) ∧
      (∀ z', ∫ z, Jmaj N δ H (alpha d e) M r₀ Zf t z z' * shearWeight w t z ≤ C * H ^ 2) ∧
      -- g bounds H|K♮| + H|∇ₓK♮| + |∇ᵥK♮| (l.1880), derivatives in the first point
      (∀ z z', H * ‖Ksharp K χ r₀ M N δ H (alpha d e) z z'‖ +
          H * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H (alpha d e) (x, z.2) z') z.1‖ +
          ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H (alpha d e) (z.1, v) z') z.2‖ ≤
        C * gMaj N δ H (alpha d e) M r₀ z z') := by
  intro δ hδ0 hδ1
  obtain ⟨n₀, rfl⟩ := hr₀d
  have hd : 2 ≤ d := by omega
  obtain ⟨C1, hC1, h1⟩ := Ksharp_pointwise_le hd hs0 hKreg hK hχ hαs hr₀
  obtain ⟨C2, hC2, h2⟩ := gMaj_clauses hd hw e hf
  obtain ⟨C3, hC3, h3⟩ := Kdiff_clause hd hs0 hKreg hK hχ e hαs hw n₀ hκ.le
  obtain ⟨C4, hC4, h4⟩ := Jmaj_L1_clauses hd hKreg hs0 hK hrange hw hf hZ e
  obtain ⟨C5, hC5, h5⟩ := Jmaj_div_clause hd hKreg hs0 hK hrange hw hf hZ e K₀
  set C := C1 + C2 + C3 + C4 + C5 with hC
  have hle : ∀ {x a y : ℝ}, x ≤ a * y → a ≤ C → 0 ≤ y → x ≤ C * y := fun hx ha hy =>
    hx.trans (mul_le_mul_of_nonneg_right ha hy)
  have c1 : C1 ≤ C := by linarith
  have c2 : C2 ≤ C := by linarith
  have c3 : C3 ≤ C := by linarith
  have c4 : C4 ≤ C := by linarith
  have c5 : C5 ≤ C := by linarith
  refine ⟨C, by positivity, fun N H M hR t ht => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2 κ K₀ _ δ N H M hR t
  obtain ⟨j1, j2, j3, j4⟩ := h4 κ K₀ _ δ N H M hR t ht
  refine ⟨g1, g2, g3, fun z => (h3 K₀ δ N H M hR t z).1, j1, j2,
    fun z => hle (g4 z) c2 hH.le, fun z' => hle (g5 z') c2 hH.le,
    fun u hu z => hle (g6 u hu z) c2 hH.le,
    fun z => hle (h3 K₀ δ N H M hR t z).2 c3 (Real.rpow_nonneg hM.le _),
    fun z z' => ?_,
    fun z => hle (j3 z) c4 (sq_nonneg _), fun z' => hle (j4 z') c4 (sq_nonneg _),
    fun z z' => hle (h1 N δ H M hN hH hM z z') c1 (gMaj_nonneg hN hH.le hM _ _)⟩
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by linarith [hR.1])
  have h := h5 κ _ δ N H M hκ.le hR t ht z z'
  rw [mul_assoc] at h ⊢
  exact hle h c5 (mul_nonneg (by linarith) (Real.rpow_nonneg hN.le _))

end Assembly

end KineticRiesz.Impl.LaneC.ShiftsAux
