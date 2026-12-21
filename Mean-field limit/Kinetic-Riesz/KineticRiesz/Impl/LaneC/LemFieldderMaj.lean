module

public import KineticRiesz.Impl.LaneC.LemFieldderMajW
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Impl.LaneC.LemFieldderVelJac
public import KineticRiesz.Impl.LaneC.ShiftsJ

/-!
# lem:fieldder majorant (l.2198-2212): `|∂_{v_l} P_{ik}| ≤ C J'_{ik}` (`+ C H²` for `l = i`)

`P_{ik}` is the `k`-th summand of `P_i = (N-1)⁻¹ Σ_k P_{ik}`: in the second range the `w`-integral of
`(1 - (t-w)/H) L♮_w(z_i(w), z_k(w))`, in the third range the `w`-integral of
`-τ⁻¹ ∂_v X_{u,w}(z_i(w)) L♮_w(z_i(w), z_k(w))` over `[u,t]`. `J'_{ik} = ∫_{t₀}^t g'_{t-w}(z_i(w), z_k(w)) dw`.
The matrix `∂_v X_{u,w}` is only Lipschitz (PRD-33): we use only `flowAt_velJac_quant` and
`flowAt_regular` (`flowAt_jac_lip` enters through `velJac_quant`), never a second derivative.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents
open scoped NNReal Interval

variable {d : ℕ}

/-- `J'_{ik}` (l.2205-2210). -/
@[expose] def Jprime (N δ H α M r₀ : ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) (z z' : Phase d) : ℝ :=
  ∫ w in (max (t - H) 0)..t, gPrime N δ H α M r₀ (t - w) (flowAt Zf w t z) (flowAt Zf w t z')

/-- Second range: the summand `P_{ik}` of `U_i^{ij}` (without the factor `(N-1)⁻¹`). -/
@[expose] def PikU (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) (z z' : Phase d) :
    Pos d :=
  ∫ w in (max (t - H) 0)..t, (1 - (t - w) / H) •
    Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t z) (flowAt Zf w t z')

/-- Third range: the summand `P_{ik}` of `E_i^{ij}(u)/τ` (without the factor `(N-1)⁻¹`). -/
@[expose] def PikE (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t u : ℝ)
    (z z' : Phase d) : Pos d :=
  ∫ w in u..t, ((-(t - u)⁻¹) • velJacAt Zf u w (flowAt Zf w t z))
    (Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t z) (flowAt Zf w t z'))

/-- Integration of a per-time bound against the `J'` window. -/
theorem int_bound_J {F G : ℝ → ℝ} {a t H C1 C2 : ℝ} (ha : max (t - H) 0 ≤ a) (hat : a ≤ t)
    (hF : ContinuousOn F (Icc a t)) (hG : ContinuousOn G (Icc (max (t - H) 0) t))
    (hG0 : ∀ w ∈ Icc (max (t - H) 0) t, 0 ≤ G w) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hb : ∀ w ∈ Icc a t, F w ≤ C1 * G w + C2 * H) :
    ∫ w in a..t, F w ≤ C1 * (∫ w in (max (t - H) 0)..t, G w) + C2 * H ^ 2 := by
  have ht0 : max (t - H) 0 ≤ t := ha.trans hat
  have hGi : IntervalIntegrable G volume (max (t - H) 0) t := hG.intervalIntegrable_of_Icc ht0
  have hGi' : IntervalIntegrable G volume a t :=
    (hG.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hat
  have hFi : IntervalIntegrable F volume a t := hF.intervalIntegrable_of_Icc hat
  have hRi : IntervalIntegrable (fun w => C1 * G w + C2 * H) volume a t :=
    (hGi'.const_mul C1).add intervalIntegrable_const
  have s1 : ∫ w in a..t, F w ≤ ∫ w in a..t, (C1 * G w + C2 * H) :=
    intervalIntegral.integral_mono_on hat hFi hRi hb
  have s2 : ∫ w in a..t, (C1 * G w + C2 * H) = C1 * (∫ w in a..t, G w) + (t - a) * (C2 * H) := by
    rw [intervalIntegral.integral_add (hGi'.const_mul C1) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have s3 : ∫ w in a..t, G w ≤ ∫ w in (max (t - H) 0)..t, G w :=
    intervalIntegral.integral_mono_interval ha hat le_rfl
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun w hw =>
        hG0 w (Ioc_subset_Icc_self hw))) hGi
  have s4 : t - a ≤ H := by have := le_max_left (t - H) 0; linarith
  have s5 : 0 ≤ t - a := by linarith
  have hH : 0 ≤ H := le_trans s5 s4
  have k1 := mul_le_mul_of_nonneg_left s3 hC1
  have k2 := mul_le_mul_of_nonneg_right s4 (mul_nonneg hC2 hH)
  nlinarith

/-- The velocity column of the flow `v ↦ Z_{w,t}(x, v)`. -/
theorem flow_col {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {Cq Lj : ℝ}
    (hD : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    (hLj : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ Lj)
    (hq : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z,
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z)‖ ≤
        Cq * |u - w'|)
    {w t : ℝ} (hw : w ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hwt : w ≤ t) (x v₀ : Pos d) :
    HasFDerivAt (fun v => flowAt Zf w t (x, v))
      ((fderiv ℝ (flowAt Zf w t) (x, v₀)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) v₀ ∧
    ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      ((fderiv ℝ (flowAt Zf w t) (x, v₀)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))‖ ≤
        Cq * (t - w) ∧
    ‖(ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
      ((fderiv ℝ (flowAt Zf w t) (x, v₀)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))‖ ≤ Lj ∧
    ‖(fderiv ℝ (flowAt Zf w t) (x, v₀)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤ Lj := by
  refine ⟨(hD w t (x, v₀)).comp v₀ (hasFDerivAt_prodMk_right x v₀), ?_, ?_, ?_⟩
  · have h := hq w hw t ht (x, v₀)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h
    exact h
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (ContinuousLinearMap.norm_snd_le _ _ _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hLj _ _ _) (ContinuousLinearMap.norm_inr_le_one _ _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hLj w t (x, v₀))))) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul, mul_one]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (hLj _ _ _) (ContinuousLinearMap.norm_inr_le_one _ _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hLj w t (x, v₀)))).trans ?_
    rw [mul_one]

/-- Per-time bounds along the flow (source, target, value), `w ∈ [t₀, t]`, `σ = t - w`. -/
theorem perw_flow (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) {N δ H α : ℝ} {f : ℝ → Phase d → ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {Cq Lj Cpt CJ : ℝ}
    (hH : 0 < H) (hCq : 0 ≤ Cq) (hLj0 : 0 ≤ Lj) (hCJ : 0 ≤ CJ)
    (hD : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    (hLj : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ Lj)
    (hq : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z,
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z)‖ ≤
        Cq * |u - w'|)
    (hpt : ∀ σ, 0 ≤ σ → σ ≤ H → ∀ a c : Phase d,
      σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) c) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) c) a.2‖ +
        H * ‖Ksharp K χ r₀ M N δ H α a c‖ ≤ Cpt * gPrime N δ H α M r₀ σ a c)
    (hcl : ∀ a y : Phase d, H * ‖Ksharp K χ r₀ M N δ H α a y‖ +
        H * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) y) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) y) a.2‖ ≤
          CJ * gMaj N δ H α M r₀ a y)
    (hmint : ∀ w ∈ Icc (0 : ℝ) T, ∀ a, Integrable fun y => gMaj N δ H α M r₀ a y * f w y)
    (hmI : ∀ w ∈ Icc (0 : ℝ) T, ∀ a, ∫ y, gMaj N δ H α M r₀ a y * f w y ≤ CJ * H)
    (hfi : ∀ w ∈ Icc (0 : ℝ) T, Integrable (f w)) (hf0 : ∀ w ∈ Icc (0 : ℝ) T, ∀ y, 0 ≤ f w y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {w : ℝ}
    (hw : w ∈ Icc (max (t - H) 0) t) (x v x' v' : Pos d) :
    ‖fderiv ℝ (fun v'' => Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (x, v))
        (flowAt Zf w t (x', v''))) v'‖ ≤
      (Cq + Lj) * (Cpt * gPrime N δ H α M r₀ (t - w) (flowAt Zf w t (x, v))
        (flowAt Zf w t (x', v'))) ∧
    ‖fderiv ℝ (fun v'' => Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (x, v''))
        (flowAt Zf w t (x', v'))) v‖ ≤
      (Cq + Lj) * (Cpt * gPrime N δ H α M r₀ (t - w) (flowAt Zf w t (x, v))
        (flowAt Zf w t (x', v'))) + CJ ^ 2 * (Cq + Lj) * H ∧
    H * ‖Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (x, v)) (flowAt Zf w t (x', v'))‖ ≤
      Cpt * gPrime N δ H α M r₀ (t - w) (flowAt Zf w t (x, v)) (flowAt Zf w t (x', v')) +
        CJ ^ 2 * H := by
  have hw0 : w ∈ Icc (0 : ℝ) T := ⟨(le_max_right _ _).trans hw.1, hw.2.trans ht.2⟩
  have hσ : 0 ≤ t - w := by linarith [hw.2]
  have hσH : t - w ≤ H := by linarith [le_max_left (t - H) 0, hw.1]
  have hJd : Differentiable ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) :=
    (Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).differentiable (by norm_num)
  obtain ⟨hk1, hk2, hk3, -⟩ := flow_col hD hLj hq hw0 ht hw.2 x' v'
  obtain ⟨hi1, hi2, hi3, -⟩ := flow_col hD hLj hq hw0 ht hw.2 x v
  refine ⟨?_, ?_, ?_⟩
  · exact perw_src hJd (f w) (flowAt Zf w t (x, v)) hk1 hCq hLj0 hσ hk2 hk3
      (hpt _ hσ hσH _ _) hH.le
  · exact perw_tgt hd hs hK2 hKb hχ hr₀ hM (hfi w hw0) (hf0 w hw0) (flowAt Zf w t (x', v')) hi1
      hCq hLj0 hCJ hσ hσH hH hi2 hi3 (hpt _ hσ hσH _ _) (hcl _) (hmint w hw0 _) (hmI w hw0 _)
  · exact perw_val (hf0 w hw0) _ _ hCJ hσ hH (hpt _ hσ hσH _ _) (hcl _) (hmint w hw0 _)
      (hmI w hw0 _)

/-- `gPrime` along continuous curves is continuous. -/
theorem continuous_gPrime_comp {X : Type*} [TopologicalSpace X] {N δ H α M r₀ : ℝ} (hM : 0 < M)
    {σ : X → ℝ} {a c : X → Phase d} (hσ : Continuous σ) (ha : Continuous a) (hc : Continuous c) :
    Continuous fun x => gPrime N δ H α M r₀ (σ x) (a x) (c x) := by
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  have e : (fun x => gPrime N δ H α M r₀ (σ x) (a x) (c x)) = fun x =>
      H + ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
        posMaj ((2 : ℝ) ^ (-(m : ℝ))) ((a x).1 - (c x).1) *
        ((σ x * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
            fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) ((a x).2 - (c x).2) +
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
            bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) ((a x).2 - (c x).2)) :=
    funext fun x => gPrime_eq_sum N δ H α r₀ (σ x) hn (a x) (c x)
  rw [e]
  refine continuous_const.add (continuous_finsetSum _ fun m _ => ?_)
  have hx : Continuous fun x => (a x).1 - (c x).1 :=
    (continuous_fst.comp ha).sub (continuous_fst.comp hc)
  have hv : Continuous fun x => (a x).2 - (c x).2 :=
    (continuous_snd.comp ha).sub (continuous_snd.comp hc)
  exact ((continuous_posMaj _).comp hx).mul
    (((hσ.mul continuous_const).add continuous_const).mul
      ((continuous_fastMaj _).comp hv) |>.add
      (continuous_const.mul ((continuous_bandMaj _).comp hv)))

/-- The `J'` integrand is continuous in time. -/
theorem gPrime_flow_continuous {N δ H α M r₀ : ℝ} (hM : 0 < M) {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2) (t : ℝ) (z z' : Phase d) :
    Continuous fun w => gPrime N δ H α M r₀ (t - w) (flowAt Zf w t z) (flowAt Zf w t z') := by
  have h1 : Continuous fun w : ℝ => flowAt Zf w t z :=
    hfc.comp (continuous_id.prodMk continuous_const : Continuous fun w : ℝ => (w, t, z))
  have h2 : Continuous fun w : ℝ => flowAt Zf w t z' :=
    hfc.comp (continuous_id.prodMk continuous_const : Continuous fun w : ℝ => (w, t, z'))
  exact continuous_gPrime_comp hM (continuous_const.sub continuous_id) h1 h2

theorem abs_one_sub_div_le {t w H : ℝ} (hH : 0 < H) (h0 : 0 ≤ t - w) (h1 : t - w ≤ H) :
    |1 - (t - w) / H| ≤ 1 := by
  have a1 : (t - w) / H ≤ 1 := (div_le_one hH).2 h1
  have a0 : 0 ≤ (t - w) / H := div_nonneg h0 hH.le
  rw [abs_le]; constructor <;> linarith

/-- Second range, one direction, generic in the integrand family. -/
theorem majU_dir {T : ℝ≥0} {bf : ℝ → Pos d → Pos d} (hbf : IsParamC1On (Icc 0 (T : ℝ)) bf)
    {t H : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hH : 0 < H) {G : ℝ → ℝ}
    (hGc : ContinuousOn G (Icc (max (t - H) 0) t)) (hG0 : ∀ w ∈ Icc (max (t - H) 0) t, 0 ≤ G w)
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (v₀ : Pos d)
    (hB : ∀ w ∈ Icc (max (t - H) 0) t, ‖fderiv ℝ (bf w) v₀‖ ≤ C1 * G w + C2 * H) :
    ‖fderiv ℝ (fun v => ∫ w in (max (t - H) 0)..t, (1 - (t - w) / H) • bf w v) v₀‖ ≤
      C1 * (∫ w in (max (t - H) 0)..t, G w) + C2 * H ^ 2 := by
  set t0 := max (t - H) 0 with ht0d
  have ht0 : t0 ≤ t := max_le (by linarith) ht.1
  have hIcc : uIcc t0 t = Icc t0 t := uIcc_of_le ht0
  have hsub : uIcc t0 t ⊆ Icc 0 (T : ℝ) := by
    rw [hIcc]; exact Icc_subset_Icc (le_max_right _ _) ht.2
  set A : ℝ → Phase d → (Pos d →L[ℝ] Pos d) := fun w _ =>
    (1 - (t - w) / H) • ContinuousLinearMap.id ℝ (Pos d) with hAdef
  have hA : Continuous fun q : ℝ × Phase d => A q.1 q.2 :=
    (continuous_const.sub ((continuous_const.sub continuous_fst).div_const H)).smul
      (continuous_const : Continuous fun _ : ℝ × Phase d => ContinuousLinearMap.id ℝ (Pos d))
  have hLac : ContinuousOn (fun w => |1 - (t - w) / H|) (uIcc t0 t) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).div_const H)).abs.continuousOn
  have hAb : ∀ w ∈ uIcc t0 t, ∀ z : Phase d, ‖A w z‖ ≤ |1 - (t - w) / H| := by
    intro w _ _
    show ‖(1 - (t - w) / H) • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ |1 - (t - w) / H|
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have hAl : ∀ w ∈ uIcc t0 t, ∀ z z' : Phase d, ‖A w z - A w z'‖ ≤ (fun _ => (0 : ℝ)) w * ‖z - z'‖ :=
    fun w _ z z' => by simp [hAdef]
  have hz0 : IsParamC1On (Icc 0 (T : ℝ)) fun (_ : ℝ) (_ : Pos d) => (0 : Phase d) :=
    IsParamC1On.const continuousOn_const
  have e : (fun v => ∫ w in t0..t, (1 - (t - w) / H) • bf w v) =
      fun v => ∫ w in t0..t, A w ((fun (_ : ℝ) (_ : Pos d) => (0 : Phase d)) w v) (bf w v) := by
    funext v
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp [hAdef]
  rw [e]
  refine (norm_fderiv_integral_clm_le (S := Icc 0 (T : ℝ)) (La := fun w => |1 - (t - w) / H|)
    (Λ := fun _ => (0 : ℝ)) ht0 hsub hA hLac continuousOn_const (fun _ _ => le_rfl) hAb hAl
    hz0 hbf v₀).trans ?_
  obtain ⟨-, hDz⟩ := hz0.cont_slice hsub v₀
  obtain ⟨hb0, hDb⟩ := hbf.cont_slice hsub v₀
  rw [hIcc] at hDz hb0 hDb hLac
  refine int_bound_J le_rfl ht0
    ((continuousOn_const.mul hDz.norm |>.mul hb0.norm).add (hLac.mul hDb.norm)) hGc hG0 hC1
    hC2 fun w hw => ?_
  have hσ0 : 0 ≤ t - w := by linarith [hw.2]
  have hσH : t - w ≤ H := by linarith [le_max_left (t - H) 0, hw.1]
  have hLa1 := abs_one_sub_div_le hH hσ0 hσH
  have hDn := norm_nonneg (fderiv ℝ (bf w) v₀)
  have hR0 : 0 ≤ C1 * G w + C2 * H := by have := hG0 w hw; positivity
  have k := mul_le_mul hLa1 (hB w hw) hDn zero_le_one
  nlinarith

/-- Third range, one direction, generic in the families: the matrix `J` is bounded by `C_q|u-w|`
and `C_q (u-w)²`-Lipschitz (PRD-33 form). -/
theorem majE_dir {T : ℝ≥0} {J : ℝ → Phase d → (Pos d →L[ℝ] Pos d)}
    (hJc : Continuous fun q : ℝ × Phase d => J q.1 q.2) {Cq : ℝ} {t u H : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (max (t - H) 0) t) (hut : u < t)
    (hJb : ∀ w ∈ Icc u t, ∀ z, ‖J w z‖ ≤ Cq * |u - w|)
    (hJl : ∀ w ∈ Icc u t, ∀ z z', ‖J w z - J w z'‖ ≤ Cq * (u - w) ^ 2 * ‖z - z'‖)
    {zf : ℝ → Pos d → Phase d} {bf : ℝ → Pos d → Pos d} (hzf : IsParamC1On (Icc 0 (T : ℝ)) zf)
    (hbf : IsParamC1On (Icc 0 (T : ℝ)) bf) {G : ℝ → ℝ}
    (hGc : ContinuousOn G (Icc (max (t - H) 0) t)) (hG0 : ∀ w ∈ Icc (max (t - H) 0) t, 0 ≤ G w)
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (v₀ : Pos d)
    (hB : ∀ w ∈ Icc u t, (t - u)⁻¹ * (Cq * (u - w) ^ 2) * ‖fderiv ℝ (zf w) v₀‖ * ‖bf w v₀‖ +
      (t - u)⁻¹ * (Cq * |u - w|) * ‖fderiv ℝ (bf w) v₀‖ ≤ C1 * G w + C2 * H) :
    ‖fderiv ℝ (fun v => ∫ w in u..t, ((-(t - u)⁻¹) • J w (zf w v)) (bf w v)) v₀‖ ≤
      C1 * (∫ w in (max (t - H) 0)..t, G w) + C2 * H ^ 2 := by
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have hIcc : uIcc u t = Icc u t := uIcc_of_le hu.2
  have hsub : uIcc u t ⊆ Icc 0 (T : ℝ) := by
    rw [hIcc]; exact Icc_subset_Icc hu0 ht.2
  have hτ : 0 < (t - u)⁻¹ := inv_pos.2 (by linarith)
  have hA : Continuous fun q : ℝ × Phase d => (fun w z => (-(t - u)⁻¹) • J w z) q.1 q.2 :=
    hJc.const_smul (-(t - u)⁻¹)
  have hLac : ContinuousOn (fun w => (t - u)⁻¹ * (Cq * |u - w|)) (uIcc u t) :=
    (continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  have hΛc : ContinuousOn (fun w => (t - u)⁻¹ * (Cq * (u - w) ^ 2)) (uIcc u t) :=
    (continuous_const.mul (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).continuousOn
  have hCq : 0 ≤ Cq := by
    have := (norm_nonneg _).trans (hJb t ⟨hu.2, le_rfl⟩ 0)
    have h2 : 0 < |u - t| := abs_pos.2 (by linarith)
    exact nonneg_of_mul_nonneg_left this h2
  have hΛ0 : ∀ w ∈ uIcc u t, 0 ≤ (t - u)⁻¹ * (Cq * (u - w) ^ 2) := fun w _ => by positivity
  have hAb : ∀ w ∈ uIcc u t, ∀ z, ‖(fun w z => (-(t - u)⁻¹) • J w z) w z‖ ≤
      (t - u)⁻¹ * (Cq * |u - w|) := fun w hw z => by
    rw [hIcc] at hw
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left (hJb w hw z) hτ.le
  have hAl : ∀ w ∈ uIcc u t, ∀ z z', ‖(fun w z => (-(t - u)⁻¹) • J w z) w z -
      (fun w z => (-(t - u)⁻¹) • J w z) w z'‖ ≤ (t - u)⁻¹ * (Cq * (u - w) ^ 2) * ‖z - z'‖ := by
    intro w hw z z'
    rw [hIcc] at hw
    calc ‖(-(t - u)⁻¹) • J w z - (-(t - u)⁻¹) • J w z'‖
        = ‖(-(t - u)⁻¹) • (J w z - J w z')‖ := by rw [smul_sub]
      _ = (t - u)⁻¹ * ‖J w z - J w z'‖ := by
          rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hτ]
      _ ≤ (t - u)⁻¹ * (Cq * (u - w) ^ 2 * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left (hJl w hw z z') hτ.le
      _ = (t - u)⁻¹ * (Cq * (u - w) ^ 2) * ‖z - z'‖ := by ring
  refine (norm_fderiv_integral_clm_le (S := Icc 0 (T : ℝ)) hu.2 hsub hA hLac hΛc hΛ0 hAb hAl
    hzf hbf v₀).trans ?_
  obtain ⟨hz0, hDz⟩ := hzf.cont_slice hsub v₀
  obtain ⟨hb0, hDb⟩ := hbf.cont_slice hsub v₀
  rw [hIcc] at hDz hb0 hDb hLac hΛc
  exact int_bound_J hu.1 hu.2 ((hΛc.mul hDz.norm |>.mul hb0.norm).add (hLac.mul hDb.norm)) hGc
    hG0 hC1 hC2 hB

/-- **Majorant, second range** (l.2198-2212): `|∂_{v_k} P_{ik}| ≤ C J'_{ik}` and
`|∂_{v_i} P_{ik}| ≤ C J'_{ik} + C H²`. -/
theorem maj_U (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) {N δ H α : ℝ} {f : ℝ → Phase d → ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {Cq Lj Cpt CJ : ℝ}
    (hH : 0 < H) (hCq : 0 ≤ Cq) (hLj0 : 0 ≤ Lj) (hCJ : 0 ≤ CJ)
    (hD : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    (hLj : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ Lj)
    (hq : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z,
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z)‖ ≤
        Cq * |u - w'|)
    (hpt : ∀ σ, 0 ≤ σ → σ ≤ H → ∀ a c : Phase d,
      σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) c) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) c) a.2‖ +
        H * ‖Ksharp K χ r₀ M N δ H α a c‖ ≤ Cpt * gPrime N δ H α M r₀ σ a c)
    (hcl : ∀ a y : Phase d, H * ‖Ksharp K χ r₀ M N δ H α a y‖ +
        H * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) y) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) y) a.2‖ ≤
          CJ * gMaj N δ H α M r₀ a y)
    (hmint : ∀ w ∈ Icc (0 : ℝ) T, ∀ a, Integrable fun y => gMaj N δ H α M r₀ a y * f w y)
    (hmI : ∀ w ∈ Icc (0 : ℝ) T, ∀ a, ∫ y, gMaj N δ H α M r₀ a y * f w y ≤ CJ * H)
    (hfi : ∀ w ∈ Icc (0 : ℝ) T, Integrable (f w)) (hf0 : ∀ w ∈ Icc (0 : ℝ) T, ∀ y, 0 ≤ f w y)
    (hN : 0 < N) (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    (hfp : ∀ t, IsParamC1On (Icc 0 (T : ℝ)) fun w z => flowAt Zf w t z)
    (hLp : ∀ Ψ₁ Ψ₂ : ℝ → Pos d → Phase d, IsParamC1On (Icc 0 (T : ℝ)) Ψ₁ →
      IsParamC1On (Icc 0 (T : ℝ)) Ψ₂ →
      IsParamC1On (Icc 0 (T : ℝ)) fun w v => Lsharp K χ r₀ M N δ H α (f w) (Ψ₁ w v) (Ψ₂ w v))
    (hCpt : 0 ≤ Cpt) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x v x' v' : Pos d) :
    ‖fderiv ℝ (fun v'' => PikU K χ r₀ M N δ H α f Zf t (x, v) (x', v'')) v'‖ ≤
        (Cq + Lj) * Cpt * Jprime N δ H α M r₀ Zf t (x, v) (x', v') ∧
    ‖fderiv ℝ (fun v'' => PikU K χ r₀ M N δ H α f Zf t (x, v'') (x', v')) v‖ ≤
        (Cq + Lj) * Cpt * Jprime N δ H α M r₀ Zf t (x, v) (x', v') +
          CJ ^ 2 * (Cq + Lj) * H ^ 2 := by
  have hGc := (gPrime_flow_continuous (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM hfc t
    (x, v) (x', v')).continuousOn (s := Icc (max (t - H) 0) t)
  have hG0 : ∀ w ∈ Icc (max (t - H) 0) t, 0 ≤ gPrime N δ H α M r₀ (t - w) (flowAt Zf w t (x, v))
      (flowAt Zf w t (x', v')) := fun w hw => gPrime_nonneg hN hH hM (by linarith [hw.2]) _ _
  have hfa : IsParamC1On (Icc 0 (T : ℝ)) fun w (_ : Pos d) => flowAt Zf w t (x, v) :=
    (hfp t).comp (IsParamC1On.of_contDiff contDiff_const)
  have hfa' : IsParamC1On (Icc 0 (T : ℝ)) fun w (_ : Pos d) => flowAt Zf w t (x', v') :=
    (hfp t).comp (IsParamC1On.of_contDiff contDiff_const)
  have hfk : IsParamC1On (Icc 0 (T : ℝ)) fun w (v'' : Pos d) => flowAt Zf w t (x', v'') :=
    (hfp t).comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have hfi' : IsParamC1On (Icc 0 (T : ℝ)) fun w (v'' : Pos d) => flowAt Zf w t (x, v'') :=
    (hfp t).comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have hbK : IsParamC1On (Icc 0 (T : ℝ)) fun w v'' =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (x, v)) (flowAt Zf w t (x', v'')) :=
    hLp _ _ hfa hfk
  have hbI : IsParamC1On (Icc 0 (T : ℝ)) fun w v'' =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (x, v'')) (flowAt Zf w t (x', v')) :=
    hLp _ _ hfi' hfa'
  have hC1 : 0 ≤ (Cq + Lj) * Cpt := by positivity
  have hC2 : 0 ≤ CJ ^ 2 * (Cq + Lj) := by positivity
  constructor
  · refine (majU_dir hbK ht hH hGc hG0 hC1 (le_refl (0 : ℝ)) v' fun w hw => ?_).trans
      (le_of_eq (by rw [zero_mul, add_zero]; rfl))
    have := (perw_flow hd hs hK2 hKb hχ hr₀ hM hH hCq hLj0 hCJ hD hLj hq hpt hcl hmint hmI hfi hf0 ht hw x v x' v').1
    rw [zero_mul, add_zero, mul_assoc]; exact this
  · refine (majU_dir hbI ht hH hGc hG0 hC1 hC2 v fun w hw => ?_).trans (le_of_eq rfl)
    have := (perw_flow hd hs hK2 hKb hχ hr₀ hM hH hCq hLj0 hCJ hD hLj hq hpt hcl hmint hmI hfi hf0 ht hw x v x' v').2.1
    rw [mul_assoc (Cq + Lj)]; exact this

/-- Velocity Jacobian bounds in the form consumed by `majE_dir` (PRD-33). -/
theorem velJacAt_quant {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {Cq : ℝ}
    (hq : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z,
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z)‖ ≤
        Cq * |u - w'|)
    (hq2 : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z z',
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z) -
        blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z')‖ ≤
        Cq * (u - w') ^ 2 * ‖z - z'‖)
    {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    (∀ w ∈ Icc u t, ∀ z, ‖velJacAt Zf u w z‖ ≤ Cq * |u - w|) ∧
    (∀ w ∈ Icc u t, ∀ z z', ‖velJacAt Zf u w z - velJacAt Zf u w z'‖ ≤
      Cq * (u - w) ^ 2 * ‖z - z'‖) :=
  ⟨fun w hw z => hq u hu w ⟨hu.1.trans hw.1, hw.2.trans ht.2⟩ z,
    fun w hw z z' => hq2 u hu w ⟨hu.1.trans hw.1, hw.2.trans ht.2⟩ z z'⟩

/-- Ratios on `[u,t]`: `τ⁻¹ C_q (u-w)² ≤ C_q H` and `τ⁻¹ C_q |u-w| ≤ C_q`. -/
theorem ratio_bounds {Cq t u w H : ℝ} (hCq : 0 ≤ Cq) (hut : u < t) (htu : t - u ≤ H)
    (hw : w ∈ Icc u t) :
    (t - u)⁻¹ * (Cq * (u - w) ^ 2) ≤ Cq * H ∧ (t - u)⁻¹ * (Cq * |u - w|) ≤ Cq := by
  have hτ : 0 < t - u := by linarith
  have h1 : |u - w| ≤ t - u := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hw.1])]; linarith [hw.2]
  have h2 : (u - w) ^ 2 ≤ (t - u) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  constructor
  · rw [inv_mul_le_iff₀ hτ]
    calc Cq * (u - w) ^ 2 ≤ Cq * (t - u) ^ 2 := mul_le_mul_of_nonneg_left h2 hCq
      _ = (t - u) * (Cq * (t - u)) := by ring
      _ ≤ (t - u) * (Cq * H) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htu hCq) hτ.le
  · rw [inv_mul_le_iff₀ hτ]
    calc Cq * |u - w| ≤ Cq * (t - u) := mul_le_mul_of_nonneg_left h1 hCq
      _ = (t - u) * Cq := mul_comm _ _

/-- Per-time arithmetic, third range, `k` direction. -/
theorem majE_arith_k {X1 X2 Dz B Db Cq CL Cpt G H : ℝ} (hX2 : X2 ≤ Cq) (hCq : 0 ≤ Cq)
    (hDz : Dz = 0) (hDb0 : 0 ≤ Db) (hDb : Db ≤ CL * (Cpt * G)) :
    X1 * Dz * B + X2 * Db ≤ Cq * (CL * Cpt) * G + 0 * H := by
  have a4 : X2 * Db ≤ Cq * (CL * (Cpt * G)) := mul_le_mul hX2 hDb hDb0 hCq
  rw [hDz]
  linear_combination a4

/-- Per-time arithmetic, third range, `i` direction. -/
theorem majE_arith_i {X1 X2 Dz B Db Cq Lj CL Cpt CJ2 G H : ℝ} (hX1 : X1 ≤ Cq * H) (hX10 : 0 ≤ X1)
    (hX2 : X2 ≤ Cq) (hDz0 : 0 ≤ Dz) (hDz : Dz ≤ Lj) (hB0 : 0 ≤ B)
    (hB : H * B ≤ Cpt * G + CJ2 * H) (hDb0 : 0 ≤ Db) (hDb : Db ≤ CL * (Cpt * G) + CJ2 * CL * H)
    (hCq : 0 ≤ Cq) (hLj : 0 ≤ Lj) (hH : 0 ≤ H) :
    X1 * Dz * B + X2 * Db ≤
      (Cq * Lj * Cpt + Cq * (CL * Cpt)) * G + (Cq * Lj * CJ2 + Cq * (CJ2 * CL)) * H := by
  have a1 : X1 * Dz * B ≤ Cq * H * Lj * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul hX1 hDz hDz0 (by positivity)) hB0
  have a3 : Cq * Lj * (H * B) ≤ Cq * Lj * (Cpt * G + CJ2 * H) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have a4 : X2 * Db ≤ Cq * (CL * (Cpt * G) + CJ2 * CL * H) := mul_le_mul hX2 hDb hDb0 hCq
  linear_combination a1 + a3 + a4

/-- **Majorant, third range** (l.2198-2212), for `u ∈ [t₀, t)`. -/
theorem maj_E (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) {N δ H α : ℝ} {f : ℝ → Phase d → ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {Cq Lj Cpt CJ : ℝ}
    (hH : 0 < H) (hCq : 0 ≤ Cq) (hLj0 : 0 ≤ Lj) (hCJ : 0 ≤ CJ)
    (hD : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    (hLj : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ Lj)
    (hq : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z,
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z)‖ ≤
        Cq * |u - w'|)
    (hpt : ∀ σ, 0 ≤ σ → σ ≤ H → ∀ a c : Phase d,
      σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) c) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) c) a.2‖ +
        H * ‖Ksharp K χ r₀ M N δ H α a c‖ ≤ Cpt * gPrime N δ H α M r₀ σ a c)
    (hcl : ∀ a y : Phase d, H * ‖Ksharp K χ r₀ M N δ H α a y‖ +
        H * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, a.2) y) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (a.1, v) y) a.2‖ ≤
          CJ * gMaj N δ H α M r₀ a y)
    (hmint : ∀ w ∈ Icc (0 : ℝ) T, ∀ a, Integrable fun y => gMaj N δ H α M r₀ a y * f w y)
    (hmI : ∀ w ∈ Icc (0 : ℝ) T, ∀ a, ∫ y, gMaj N δ H α M r₀ a y * f w y ≤ CJ * H)
    (hfi : ∀ w ∈ Icc (0 : ℝ) T, Integrable (f w)) (hf0 : ∀ w ∈ Icc (0 : ℝ) T, ∀ y, 0 ≤ f w y)
    (hN : 0 < N) (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    (hfp : ∀ t, IsParamC1On (Icc 0 (T : ℝ)) fun w z => flowAt Zf w t z)
    (hLp : ∀ Ψ₁ Ψ₂ : ℝ → Pos d → Phase d, IsParamC1On (Icc 0 (T : ℝ)) Ψ₁ →
      IsParamC1On (Icc 0 (T : ℝ)) Ψ₂ →
      IsParamC1On (Icc 0 (T : ℝ)) fun w v => Lsharp K χ r₀ M N δ H α (f w) (Ψ₁ w v) (Ψ₂ w v))
    (hCpt : 0 ≤ Cpt)
    (hq2 : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z z',
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z) -
        blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z')‖ ≤
        Cq * (u - w') ^ 2 * ‖z - z'‖)
    (hJc : ∀ u, Continuous fun q : ℝ × Phase d => velJacAt Zf u q.1 q.2)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (max (t - H) 0) t) (hut : u < t)
    (x v x' v' : Pos d) :
    ‖fderiv ℝ (fun v'' => PikE K χ r₀ M N δ H α f Zf t u (x, v) (x', v'')) v'‖ ≤
        Cq * ((Cq + Lj) * Cpt) * Jprime N δ H α M r₀ Zf t (x, v) (x', v') ∧
    ‖fderiv ℝ (fun v'' => PikE K χ r₀ M N δ H α f Zf t u (x, v'') (x', v')) v‖ ≤
        (Cq * Lj * Cpt + Cq * ((Cq + Lj) * Cpt)) * Jprime N δ H α M r₀ Zf t (x, v) (x', v') +
          (Cq * Lj * CJ ^ 2 + Cq * (CJ ^ 2 * (Cq + Lj))) * H ^ 2 := by
  have hu0 : u ∈ Icc (0 : ℝ) T := ⟨(le_max_right _ _).trans hu.1, hu.2.trans ht.2⟩
  have htu : t - u ≤ H := by linarith [le_max_left (t - H) 0, hu.1]
  obtain ⟨hJb, hJl⟩ := velJacAt_quant hq hq2 hu0 ht
  have hGc := (gPrime_flow_continuous (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM hfc t
    (x, v) (x', v')).continuousOn (s := Icc (max (t - H) 0) t)
  have hG0 : ∀ w ∈ Icc (max (t - H) 0) t, 0 ≤ gPrime N δ H α M r₀ (t - w) (flowAt Zf w t (x, v))
      (flowAt Zf w t (x', v')) := fun w hw => gPrime_nonneg hN hH hM (by linarith [hw.2]) _ _
  have hfa : IsParamC1On (Icc 0 (T : ℝ)) fun w (_ : Pos d) => flowAt Zf w t (x, v) :=
    (hfp t).comp (IsParamC1On.of_contDiff contDiff_const)
  have hfa' : IsParamC1On (Icc 0 (T : ℝ)) fun w (_ : Pos d) => flowAt Zf w t (x', v') :=
    (hfp t).comp (IsParamC1On.of_contDiff contDiff_const)
  have hfk : IsParamC1On (Icc 0 (T : ℝ)) fun w (v'' : Pos d) => flowAt Zf w t (x', v'') :=
    (hfp t).comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have hfi' : IsParamC1On (Icc 0 (T : ℝ)) fun w (v'' : Pos d) => flowAt Zf w t (x, v'') :=
    (hfp t).comp (IsParamC1On.of_contDiff (contDiff_const.prodMk contDiff_id))
  have hbK : IsParamC1On (Icc 0 (T : ℝ)) fun w v'' =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (x, v)) (flowAt Zf w t (x', v'')) :=
    hLp _ _ hfa hfk
  have hbI : IsParamC1On (Icc 0 (T : ℝ)) fun w v'' =>
      Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (x, v'')) (flowAt Zf w t (x', v')) :=
    hLp _ _ hfi' hfa'
  have hwin : ∀ w ∈ Icc u t, w ∈ Icc (max (t - H) 0) t := fun w hw => ⟨hu.1.trans hw.1, hw.2⟩
  constructor
  · have hC1 : 0 ≤ Cq * ((Cq + Lj) * Cpt) := by positivity
    refine (majE_dir (hJc u) ht hu hut hJb hJl hfa hbK hGc hG0 hC1 (le_refl (0 : ℝ)) v'
      fun w hw => ?_).trans (le_of_eq (by rw [zero_mul, add_zero]; rfl))
    have hP := (perw_flow hd hs hK2 hKb hχ hr₀ hM hH hCq hLj0 hCJ hD hLj hq hpt hcl hmint hmI hfi hf0 ht (hwin w hw) x v x' v').1
    obtain ⟨-, hr2⟩ := ratio_bounds hCq hut htu hw
    exact majE_arith_k hr2 hCq (by simp) (norm_nonneg _) hP
  · have hC1 : 0 ≤ Cq * Lj * Cpt + Cq * ((Cq + Lj) * Cpt) := by positivity
    have hC2 : 0 ≤ Cq * Lj * CJ ^ 2 + Cq * (CJ ^ 2 * (Cq + Lj)) := by positivity
    refine (majE_dir (hJc u) ht hu hut hJb hJl hfi' hbI hGc hG0 hC1 hC2 v
      fun w hw => ?_).trans le_rfl
    have hP := perw_flow hd hs hK2 hKb hχ hr₀ hM hH hCq hLj0 hCJ hD hLj hq hpt hcl hmint hmI hfi hf0 ht (hwin w hw) x v x' v'
    obtain ⟨hr1, hr2⟩ := ratio_bounds hCq hut htu hw
    have hw0 : w ∈ Icc (0 : ℝ) T := ⟨hu0.1.trans hw.1, hw.2.trans ht.2⟩
    have hcol := flow_col hD hLj hq hw0 ht hw.2 x v
    have hDz : ‖fderiv ℝ (fun v'' => flowAt Zf w t (x, v'')) v‖ ≤ Lj := by
      rw [hcol.1.fderiv]; exact hcol.2.2.2
    have hτ : 0 < (t - u)⁻¹ := inv_pos.2 (by linarith)
    exact majE_arith_i hr1 (by positivity) hr2 (norm_nonneg _) hDz (norm_nonneg _) hP.2.2
      (norm_nonneg _) hP.2.1 hCq hLj0 hH.le

theorem Jprime_nonneg {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {t : ℝ} (ht : 0 ≤ t) (z z' : Phase d) :
    0 ≤ Jprime N δ H α M r₀ Zf t z z' :=
  intervalIntegral.integral_nonneg (max_le (by linarith) ht) fun w hw =>
    gPrime_nonneg hN hH hM (by linarith [hw.2]) _ _

/-- **Majorant** (l.2198-2212): `|∂_v P_{ik}| ≤ C J'_{ik}` in the `k` velocity, and
`≤ C J'_{ik} + C H²` in the `i` velocity, for both summands of `P_{ik}`. Uses only `velJac_quant`
and `flowAt_jac_lip` for the flow (PRD-33) and the proved `shift_J` clauses. -/
theorem fieldder_majorant (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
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
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x v x' v' : Pos d,
      ‖fderiv ℝ (fun v'' => PikU K χ r₀ M N δ H (alpha d e) f Zf t (x, v) (x', v'')) v'‖ ≤
          C * Jprime N δ H (alpha d e) M r₀ Zf t (x, v) (x', v') ∧
      ‖fderiv ℝ (fun v'' => PikU K χ r₀ M N δ H (alpha d e) f Zf t (x, v'') (x', v')) v‖ ≤
          C * Jprime N δ H (alpha d e) M r₀ Zf t (x, v) (x', v') + C * H ^ 2 ∧
      ∀ u ∈ Icc (max (t - H) 0) t, u < t →
        ‖fderiv ℝ (fun v'' => PikE K χ r₀ M N δ H (alpha d e) f Zf t u (x, v) (x', v'')) v'‖ ≤
            C * Jprime N δ H (alpha d e) M r₀ Zf t (x, v) (x', v') ∧
        ‖fderiv ℝ (fun v'' => PikE K χ r₀ M N δ H (alpha d e) f Zf t u (x, v'') (x', v')) v‖ ≤
            C * Jprime N δ H (alpha d e) M r₀ Zf t (x, v) (x', v') + C * H ^ 2 := by
  intro δ hδ0 hδ1
  have hd : 2 ≤ d := by omega
  obtain ⟨CJ, hCJ0, hSJ⟩ := shift_J hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf Zf hZ
    χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨Cpt, hCpt0, hpt⟩ := Ksharp_pointwise_sigma hd hs0 hKreg hK hχ hαs hr₀
  obtain ⟨Cq, hCq, hQ⟩ := flowAt_velJac_quant hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨hD, hfc, -, Lj, hLj⟩ := flowAt_regular hd hKreg hs0 hK hrange hw hf hZ
  have hLj0 : 0 ≤ Lj := (norm_nonneg _).trans (hLj 0 0 0)
  have hCJ : 0 ≤ CJ := hCJ0.le
  set C := (Cq + Lj) * Cpt + CJ ^ 2 * (Cq + Lj) + (Cq * Lj * Cpt + Cq * ((Cq + Lj) * Cpt)) +
    (Cq * Lj * CJ ^ 2 + Cq * (CJ ^ 2 * (Cq + Lj))) + 1 with hC
  have hCpt : 0 ≤ Cpt := hCpt0.le
  refine ⟨C, by positivity, fun N H M hR t ht x v x' v' => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  obtain ⟨-, -, hmint, -, -, -, -, -, hmI, -, -, -, -, hcl⟩ := hSJ N H M hR t ht
  have hq : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z,
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z)‖ ≤
        Cq * |u - w'| := fun u hu w' hw' z => (hQ u hu w' hw' z z).1
  have hq2 : ∀ u ∈ Icc (0 : ℝ) T, ∀ w' ∈ Icc (0 : ℝ) T, ∀ z z',
      ‖blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z) -
        blkL (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)) (fderiv ℝ (flowAt Zf u w') z')‖ ≤
        Cq * (u - w') ^ 2 * ‖z - z'‖ := fun u hu w' hw' z z' => (hQ u hu w' hw' z z').2.1
  have hJc : ∀ u, Continuous fun q : ℝ × Phase d => velJacAt Zf u q.1 q.2 := fun u =>
    (velJacAt_props hd hKreg hs0 hK hrange hw hf hZ u).1
  have hpt' : ∀ σ, 0 ≤ σ → σ ≤ H → ∀ a c : Phase d,
      σ * ‖fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H (alpha d e) (x, a.2) c) a.1‖ +
        ‖fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H (alpha d e) (a.1, v) c) a.2‖ +
        H * ‖Ksharp K χ r₀ M N δ H (alpha d e) a c‖ ≤
          Cpt * gPrime N δ H (alpha d e) M r₀ σ a c := fun σ h0 h1 a c =>
    hpt N δ H M σ hN hH hM h0 h1 a c
  have hfi : ∀ w ∈ Icc (0 : ℝ) T, Integrable (f w) := fun w hw => f_integrable hf₀ hf hw
  have hf0 : ∀ w ∈ Icc (0 : ℝ) T, ∀ y, 0 ≤ f w y := fun w hw y => hf.nonneg w hw y
  have hfp : ∀ t, IsParamC1On (Icc 0 (T : ℝ)) fun w z => flowAt Zf w t z := fun t =>
    flow_param hd hKreg hs0 hK hrange hw hf hZ _ t
  have hLp : ∀ Ψ₁ Ψ₂ : ℝ → Pos d → Phase d, IsParamC1On (Icc 0 (T : ℝ)) Ψ₁ →
      IsParamC1On (Icc 0 (T : ℝ)) Ψ₂ →
      IsParamC1On (Icc 0 (T : ℝ)) fun w v =>
        Lsharp K χ r₀ M N δ H (alpha d e) (f w) (Ψ₁ w v) (Ψ₂ w v) := fun Ψ₁ Ψ₂ h1 h2 =>
    Lsharp_param hd hs0 hKreg hK hχ hf₀ hf hr₀ hM N δ H (alpha d e) h1 h2
  have hJ0 := Jprime_nonneg (δ := δ) (α := alpha d e) (r₀ := r₀) hN hH hM (Zf := Zf) ht.1
    (x, v) (x', v')
  have hH2 : 0 ≤ H ^ 2 := sq_nonneg _
  have hU := maj_U hd hs0 hKreg hK hχ hr₀ hM hH hCq hLj0 hCJ hD hLj hq hpt' hcl hmint hmI hfi hf0
    hN hfc hfp hLp hCpt ht x v x' v'
  have c1 : (Cq + Lj) * Cpt ≤ C := by
    have : 0 ≤ CJ ^ 2 * (Cq + Lj) + (Cq * Lj * Cpt + Cq * ((Cq + Lj) * Cpt)) +
      (Cq * Lj * CJ ^ 2 + Cq * (CJ ^ 2 * (Cq + Lj))) := by positivity
    linarith
  have c2 : CJ ^ 2 * (Cq + Lj) ≤ C := by
    have : 0 ≤ (Cq + Lj) * Cpt + (Cq * Lj * Cpt + Cq * ((Cq + Lj) * Cpt)) +
      (Cq * Lj * CJ ^ 2 + Cq * (CJ ^ 2 * (Cq + Lj))) := by positivity
    linarith
  have c3 : Cq * Lj * Cpt + Cq * ((Cq + Lj) * Cpt) ≤ C := by
    have : 0 ≤ (Cq + Lj) * Cpt + CJ ^ 2 * (Cq + Lj) +
      (Cq * Lj * CJ ^ 2 + Cq * (CJ ^ 2 * (Cq + Lj))) := by positivity
    linarith
  have c4 : Cq * Lj * CJ ^ 2 + Cq * (CJ ^ 2 * (Cq + Lj)) ≤ C := by
    have : 0 ≤ (Cq + Lj) * Cpt + CJ ^ 2 * (Cq + Lj) +
      (Cq * Lj * Cpt + Cq * ((Cq + Lj) * Cpt)) := by positivity
    linarith
  have c5 : Cq * ((Cq + Lj) * Cpt) ≤ C := by
    have : 0 ≤ Cq * Lj * Cpt := by positivity
    linarith
  refine ⟨hU.1.trans (mul_le_mul_of_nonneg_right c1 hJ0),
    hU.2.trans (add_le_add (mul_le_mul_of_nonneg_right c1 hJ0) (mul_le_mul_of_nonneg_right c2 hH2)),
    fun u hu hut => ?_⟩
  have hE := maj_E hd hs0 hKreg hK hχ hr₀ hM hH hCq hLj0 hCJ hD hLj hq hpt' hcl hmint hmI hfi hf0
    hN hfc hfp hLp hCpt hq2 hJc ht hu hut x v x' v'
  exact ⟨hE.1.trans (mul_le_mul_of_nonneg_right c5 hJ0),
    hE.2.trans (add_le_add (mul_le_mul_of_nonneg_right c3 hJ0) (mul_le_mul_of_nonneg_right c4 hH2))⟩

end KineticRiesz.Impl.LaneC.LemFieldderAux
