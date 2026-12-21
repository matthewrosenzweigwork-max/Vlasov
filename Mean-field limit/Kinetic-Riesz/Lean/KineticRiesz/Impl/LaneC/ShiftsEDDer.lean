module

public import KineticRiesz.Impl.LaneC.ShiftsEDVal
public import KineticRiesz.Impl.LaneC.LemFieldderMajGen

/-!
# S4 (eq:ED, l.1986-2015), E2: calm constants of `Y ↦ -∫_u^t A(w, y_i(w)) B_Y(w) dw`

`A` is `∂_vX_{u,w}` (for `E`) or `∂_vV_{u,w}` (for `∂_u E`); it is bounded and Lipschitz in the state,
but not differentiable there (the flow is only `C¹` with Lipschitz Jacobian). So the label-`k`
derivative bounds of eq:ED are stated as calm (pointwise upper-Lipschitz) constants
`∫_u^t (Λ(w) |D_k z_i(w)| |B(w)| + L_A(w) |D_k B(w)|) dw + ε`:

* `integral_clm_calm`: the uniform first-order estimate for `v ↦ ∫ A(w, z(w,v)) b(w,v) dw`. Its proof
  is a copy of lane C's `LemFieldderAux.norm_fderiv_integral_clm_le` (staged LemFieldderMajGen),
  stopped before the final `norm_fderiv_le_of_eps` step, so that it returns the calm estimate itself.
* `tmpl_calm`: the same for a single label update `z_k := emb x` (`emb x = (x, v_k)` or `(x_k, x)`).
* `fderiv_zf_le`, `fderiv_bf_eq`, `sum_mF_le`: `Σ_k |D_k z_i| ≤ L` (only `k = i` moves the target) and
  `D_k B = ∂_{z_k} B ∘ inl/inr`.
* `calm_sum_finish`: summing the constants against the per-time majorant.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal Interval

section Calm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Calm estimate for `v ↦ ∫_a^b A(w, z(w,v)) b(w,v) dw`** (proof copied from lane C's
`norm_fderiv_integral_clm_le`). -/
theorem integral_clm_calm [FiniteDimensional ℝ E] {S : Set ℝ}
    {A : ℝ → G → (F →L[ℝ] F)} {zf : ℝ → E → G} {bf : ℝ → E → F} {La Λ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsub : uIcc a b ⊆ S) (hA : Continuous fun q : ℝ × G => A q.1 q.2)
    (hLa : ContinuousOn La (uIcc a b)) (hΛ : ContinuousOn Λ (uIcc a b))
    (hΛ0 : ∀ w ∈ uIcc a b, 0 ≤ Λ w)
    (hAb : ∀ w ∈ uIcc a b, ∀ z, ‖A w z‖ ≤ La w)
    (hAl : ∀ w ∈ uIcc a b, ∀ z z', ‖A w z - A w z'‖ ≤ Λ w * ‖z - z'‖)
    (hz : LemFieldderAux.IsParamC1On S zf) (hb : LemFieldderAux.IsParamC1On S bf) (v₀ : E) :
    IntervalIntegrable (fun w =>
      Λ w * ‖fderiv ℝ (zf w) v₀‖ * ‖bf w v₀‖ + La w * ‖fderiv ℝ (bf w) v₀‖) volume a b ∧
    ∀ ε > 0, ∀ᶠ v in 𝓝 v₀,
      ‖(∫ w in a..b, A w (zf w v) (bf w v)) - ∫ w in a..b, A w (zf w v₀) (bf w v₀)‖ ≤
        ((∫ w in a..b, (Λ w * ‖fderiv ℝ (zf w) v₀‖ * ‖bf w v₀‖ + La w * ‖fderiv ℝ (bf w) v₀‖)) + ε) *
          ‖v - v₀‖ := by
  obtain ⟨hz0, hDz0⟩ := hz.cont_slice hsub v₀
  obtain ⟨hb0, hDb0⟩ := hb.cont_slice hsub v₀
  have hLa0 : ∀ w ∈ uIcc a b, 0 ≤ La w := fun w hw => (norm_nonneg _).trans (hAb w hw 0)
  set mainF : ℝ → ℝ := fun w =>
    Λ w * ‖fderiv ℝ (zf w) v₀‖ * ‖bf w v₀‖ + La w * ‖fderiv ℝ (bf w) v₀‖ with hmainF
  have hmainc : ContinuousOn mainF (uIcc a b) :=
    ((hΛ.mul hDz0.norm).mul hb0.norm).add (hLa.mul hDb0.norm)
  have hmain0 : ∀ w ∈ uIcc a b, 0 ≤ mainF w := fun w hw => by
    have := hΛ0 w hw; have := hLa0 w hw; simp only [hmainF]; positivity
  have hI0 : 0 ≤ ∫ w in a..b, mainF w :=
    intervalIntegral.integral_nonneg hab fun w hw => hmain0 w (Icc_subset_uIcc hw)
  have hGc : ∀ v, ContinuousOn (fun w => A w (zf w v) (bf w v)) (uIcc a b) := fun v => by
    obtain ⟨h1, -⟩ := hz.cont_slice hsub v
    obtain ⟨h2, -⟩ := hb.cont_slice hsub v
    exact (hA.comp_continuousOn (continuousOn_id.prodMk h1)).clm_apply h2
  refine ⟨hmainc.intervalIntegrable, fun ε hε => ?_⟩
  obtain ⟨Bz, -, hBz⟩ := LemFieldderAux.exists_bound_uIcc hDz0.norm
  obtain ⟨Bb, -, hBb⟩ := LemFieldderAux.exists_bound_uIcc hb0.norm
  obtain ⟨Bdb, hBdb0, hBdb⟩ := LemFieldderAux.exists_bound_uIcc hDb0.norm
  obtain ⟨BLa, hBLa0, hBLa⟩ := LemFieldderAux.exists_bound_uIcc hLa
  obtain ⟨BΛ, hBΛ0, hBΛ⟩ := LemFieldderAux.exists_bound_uIcc hΛ
  have hBz0 : 0 ≤ Bz := (abs_nonneg _).trans (hBz a left_mem_uIcc)
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb a left_mem_uIcc)
  set C₀ := BΛ * (Bz + Bb + 1) + BLa with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hba : 0 ≤ b - a := by linarith
  set ε₁ := min 1 (ε / (C₀ * (b - a) + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁e : ε₁ * (C₀ * (b - a)) ≤ ε := by
    have h1 : ε₁ ≤ ε / (C₀ * (b - a) + 1) := min_le_right _ _
    have h2 : 0 ≤ C₀ * (b - a) := by positivity
    calc ε₁ * (C₀ * (b - a)) ≤ ε / (C₀ * (b - a) + 1) * (C₀ * (b - a)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  obtain ⟨ρz, hρz, hz1⟩ := hz.unif_fo hsub v₀ hε₁0
  obtain ⟨ρb, hρb, hb1⟩ := hb.unif_fo hsub v₀ hε₁0
  set ρ := min (min ρz ρb) (ε₁ / (Bdb + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρz hρb) (by positivity)
  filter_upwards [ball_mem_nhds v₀ hρ0] with v hv
  have hvz : v ∈ ball v₀ ρz := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hv
  have hvb : v ∈ ball v₀ ρb := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hv
  have hnh : ‖v - v₀‖ < ε₁ / (Bdb + 1) :=
    lt_of_lt_of_le (by rw [← dist_eq_norm]; exact mem_ball.1 hv) (min_le_right _ _)
  set nh := ‖v - v₀‖ with hnhd
  have hnh0 : 0 ≤ nh := norm_nonneg _
  have fo : ∀ {X : F} {Y : F} {φ : E →L[ℝ] F}, ‖X - Y - φ (v - v₀)‖ ≤ ε₁ * nh →
      ‖X - Y‖ ≤ (‖φ‖ + ε₁) * nh := by
    intro X Y φ h
    calc ‖X - Y‖ = ‖(X - Y - φ (v - v₀)) + φ (v - v₀)‖ := by rw [sub_add_cancel]
      _ ≤ ε₁ * nh + ‖φ‖ * nh := (norm_add_le _ _).trans (add_le_add h (φ.le_opNorm _))
      _ = (‖φ‖ + ε₁) * nh := by ring
  have fo' : ∀ {X : G} {Y : G} {φ : E →L[ℝ] G}, ‖X - Y - φ (v - v₀)‖ ≤ ε₁ * nh →
      ‖X - Y‖ ≤ (‖φ‖ + ε₁) * nh := by
    intro X Y φ h
    calc ‖X - Y‖ = ‖(X - Y - φ (v - v₀)) + φ (v - v₀)‖ := by rw [sub_add_cancel]
      _ ≤ ε₁ * nh + ‖φ‖ * nh := (norm_add_le _ _).trans (add_le_add h (φ.le_opNorm _))
      _ = (‖φ‖ + ε₁) * nh := by ring
  have hpt : ∀ w ∈ uIcc a b, ‖A w (zf w v) (bf w v) - A w (zf w v₀) (bf w v₀)‖ ≤
      nh * mainF w + nh * (ε₁ * C₀) := by
    intro w hw
    have ez := fo' (hz1 w hw v hvz)
    have eb := fo (hb1 w hw v hvb)
    have hDb := (le_abs_self _).trans (hBdb w hw)
    have hDz := (le_abs_self _).trans (hBz w hw)
    have hb0w := (le_abs_self _).trans (hBb w hw)
    have hLw := (le_abs_self _).trans (hBLa w hw)
    have hΛw := (le_abs_self _).trans (hBΛ w hw)
    have hΛw0 := hΛ0 w hw
    have hLw0 := hLa0 w hw
    have ebn : ‖bf w v‖ ≤ ‖bf w v₀‖ + ε₁ := by
      have h1 : ‖bf w v - bf w v₀‖ ≤ ε₁ := by
        refine eb.trans ?_
        have : (‖fderiv ℝ (bf w) v₀‖ + ε₁) * nh ≤ (Bdb + 1) * nh := by gcongr
        refine this.trans ?_
        have := (lt_div_iff₀' (by positivity : (0 : ℝ) < Bdb + 1)).1 hnh
        linarith
      calc ‖bf w v‖ = ‖bf w v₀ + (bf w v - bf w v₀)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl h1)
    have hsplit : A w (zf w v) (bf w v) - A w (zf w v₀) (bf w v₀) =
        (A w (zf w v) - A w (zf w v₀)) (bf w v) + A w (zf w v₀) (bf w v - bf w v₀) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
    rw [hsplit]
    have t1 : ‖(A w (zf w v) - A w (zf w v₀)) (bf w v)‖ ≤
        Λ w * ((‖fderiv ℝ (zf w) v₀‖ + ε₁) * nh) * (‖bf w v₀‖ + ε₁) := by
      refine ((A w (zf w v) - A w (zf w v₀)).le_opNorm _).trans ?_
      refine mul_le_mul ((hAl w hw _ _).trans (mul_le_mul_of_nonneg_left ez hΛw0)) ebn
        (norm_nonneg _) (by positivity)
    have t2 : ‖A w (zf w v₀) (bf w v - bf w v₀)‖ ≤ La w * ((‖fderiv ℝ (bf w) v₀‖ + ε₁) * nh) :=
      ((A w (zf w v₀)).le_opNorm _).trans (mul_le_mul (hAb w hw _) eb (norm_nonneg _) hLw0)
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    simp only [hmainF, hC₀]
    have hq : 0 ≤ ‖fderiv ℝ (zf w) v₀‖ := norm_nonneg _
    have hq' : 0 ≤ ‖bf w v₀‖ := norm_nonneg _
    have k1 : Λ w * (‖fderiv ℝ (zf w) v₀‖ + ‖bf w v₀‖ + ε₁) ≤ BΛ * (Bz + Bb + 1) :=
      mul_le_mul hΛw (by linarith) (by positivity) hBΛ0
    have k2 : 0 ≤ nh * ε₁ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left k1 k2, mul_le_mul_of_nonneg_left hLw k2]
  have hi : ∀ v, IntervalIntegrable (fun w => A w (zf w v) (bf w v)) volume a b :=
    fun v => (hGc v).intervalIntegrable
  rw [← intervalIntegral.integral_sub (hi v) (hi v₀)]
  have hbd : IntervalIntegrable (fun w => nh * mainF w + nh * (ε₁ * C₀)) volume a b :=
    ((continuousOn_const.mul hmainc).add continuousOn_const).intervalIntegrable
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun w hw => hpt w (Ioc_subset_Icc_self.trans Icc_subset_uIcc hw)) hbd).trans ?_
  rw [intervalIntegral.integral_add (hmainc.intervalIntegrable.const_mul nh)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hε₁e hnh0]

end Calm

variable {d : ℕ}

section Tmpl

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Only the label `k = i` moves the target path: `‖D_x z_i(w)‖ ≤ (k = i ? L : 0)`. -/
theorem fderiv_zf_le {L : ℝ} (hL0 : 0 ≤ L)
    (hDf : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    (hL : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ L) {N : ℕ} (Z : Config d N) (i k : Fin N)
    (w' t : ℝ) {emb : Pos d → Phase d} {Lemb : Pos d →L[ℝ] Phase d}
    (hemb : ∀ x, HasFDerivAt emb Lemb x) (hLemb : ‖Lemb‖ ≤ 1) (x₀ : Pos d) :
    ‖fderiv ℝ (fun x => flowAt Zf w' t (Function.update Z k (emb x) i)) x₀‖ ≤
      if k = i then L else 0 := by
  by_cases hki : k = i
  · rw [if_pos hki]
    subst hki
    simp only [Function.update_self]
    have h := (hDf w' t (emb x₀)).comp x₀ (hemb x₀)
    rw [show (fun x => flowAt Zf w' t (emb x)) = flowAt Zf w' t ∘ emb from rfl, h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ (flowAt Zf w' t) (emb x₀)‖ * ‖Lemb‖ ≤ L * 1 :=
          mul_le_mul (hL _ _ _) hLemb (norm_nonneg _) hL0
      _ = L := mul_one L
  · rw [if_neg hki]
    have e : (fun x => flowAt Zf w' t (Function.update Z k (emb x) i)) =
        fun _ => flowAt Zf w' t (Z i) :=
      funext fun x => by rw [Function.update_of_ne (Ne.symm hki)]
    rw [e, fderiv_const_apply, norm_zero]

/-- `D_x B(Z with z_k := emb x) = ∂_{z_k} B ∘ D emb`. -/
theorem fderiv_bf_eq {N : ℕ} (Z : Config d N) (k : Fin N) {Ψ : Config d N → Pos d}
    (hΨ : DifferentiableAt ℝ (fun p : Phase d => Ψ (Function.update Z k p)) (Z k))
    {emb : Pos d → Phase d} {Lemb : Pos d →L[ℝ] Phase d} (hemb : ∀ x, HasFDerivAt emb Lemb x)
    {x₀ : Pos d} (hx₀ : emb x₀ = Z k) :
    fderiv ℝ (fun x => Ψ (Function.update Z k (emb x))) x₀ =
      (fderiv ℝ (fun p : Phase d => Ψ (Function.update Z k p)) (Z k)).comp Lemb := by
  have h1 : HasFDerivAt (fun p : Phase d => Ψ (Function.update Z k p))
      (fderiv ℝ (fun p : Phase d => Ψ (Function.update Z k p)) (Z k)) (emb x₀) := by
    rw [hx₀]; exact hΨ.hasFDerivAt
  exact (h1.comp x₀ (hemb x₀)).fderiv

/-- **Calm template.** For `F(Y) = -∫_u^t A(w, y_i(w)) B_Y(w) dw` and the update `z_k := emb x`. -/
theorem tmpl_calm (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {A : ℝ → Phase d → (Pos d →L[ℝ] Pos d)} (hA : Continuous fun q : ℝ × Phase d => A q.1 q.2)
    {La Λ : ℝ → ℝ} {u t : ℝ} (hut : u ≤ t) (hu : u ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T)
    (hLa : ContinuousOn La (uIcc u t)) (hΛ : ContinuousOn Λ (uIcc u t))
    (hΛ0 : ∀ w' ∈ uIcc u t, 0 ≤ Λ w') (hAb : ∀ w' ∈ uIcc u t, ∀ z, ‖A w' z‖ ≤ La w')
    (hAl : ∀ w' ∈ uIcc u t, ∀ z z', ‖A w' z - A w' z'‖ ≤ Λ w' * ‖z - z'‖)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) (i j k : Fin N) {emb : Pos d → Phase d} (hemb : ContDiff ℝ 1 emb)
    {x₀ : Pos d} (hx₀ : emb x₀ = Z k) :
    IntervalIntegrable (fun w' => Λ w' *
        ‖fderiv ℝ (fun x => flowAt Zf w' t (Function.update Z k (emb x) i)) x₀‖ *
        ‖Bfield K χ r₀ M δ H α f Zf src Z i j t w'‖ + La w' *
        ‖fderiv ℝ (fun x => Bfield K χ r₀ M δ H α f Zf src (Function.update Z k (emb x)) i j t w')
          x₀‖) volume u t ∧
    ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      ‖(-∫ w' in u..t, A w' (flowAt Zf w' t (Function.update Z k (emb x) i))
          (Bfield K χ r₀ M δ H α f Zf src (Function.update Z k (emb x)) i j t w')) -
        (-∫ w' in u..t, A w' (flowAt Zf w' t (Z i)) (Bfield K χ r₀ M δ H α f Zf src Z i j t w'))‖ ≤
      ((∫ w' in u..t, (Λ w' *
        ‖fderiv ℝ (fun x => flowAt Zf w' t (Function.update Z k (emb x) i)) x₀‖ *
        ‖Bfield K χ r₀ M δ H α f Zf src Z i j t w'‖ + La w' *
        ‖fderiv ℝ (fun x => Bfield K χ r₀ M δ H α f Zf src (Function.update Z k (emb x)) i j t w')
          x₀‖)) + ε) * ‖x - x₀‖ := by
  have hsub : uIcc u t ⊆ Icc 0 (T : ℝ) := uIcc_subset_Icc hu ht
  have hemb' : LemFieldderAux.IsParamC1On (Icc 0 (T : ℝ)) fun (_ : ℝ) (x : Pos d) => emb x :=
    LemFieldderAux.IsParamC1On.of_contDiff hemb
  have hzf := (LemFieldderAux.flow_param hd hK2 hs hKb hr hw hsol hZ (Icc 0 (T : ℝ)) t).comp
    ((upd_param (Icc 0 (T : ℝ)) Z k i).comp hemb')
  have hbf := LemFieldderAux.Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α src
    (fun _ x => Function.update Z k (emb x)) (fun m => (upd_param _ Z k m).comp hemb') i j t
  have e0 : Function.update Z k (emb x₀) = Z := by rw [hx₀, Function.update_eq_self]
  obtain ⟨h1, h2⟩ := integral_clm_calm hut hsub hA hLa hΛ hΛ0 hAb hAl hzf hbf x₀
  simp only [e0] at h1 h2
  refine ⟨h1, fun ε hε => (h2 ε hε).mono fun x hx => ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact hx

/-- Summing the per-label integrands at one time: `Σ_k |D_k z_i| ≤ L` and `D_k B = ∂_{z_k}B ∘ Lemb`. -/
theorem sum_mF_le {L : ℝ} (hL0 : 0 ≤ L)
    (hDf : ∀ a b z, HasFDerivAt (flowAt Zf a b) (fderiv ℝ (flowAt Zf a b) z) z)
    (hL : ∀ a b z, ‖fderiv ℝ (flowAt Zf a b) z‖ ≤ L) {N : ℕ} (Z : Config d N) (i : Fin N)
    (w' t : ℝ) (Ψ : Config d N → Pos d)
    (hΨ : ∀ k, DifferentiableAt ℝ (fun p : Phase d => Ψ (Function.update Z k p)) (Z k))
    {emb : Fin N → Pos d → Phase d} {Lemb : Pos d →L[ℝ] Phase d}
    (hemb : ∀ k x, HasFDerivAt (emb k) Lemb x) (hLemb : ‖Lemb‖ ≤ 1) {x₀ : Fin N → Pos d}
    (hx₀ : ∀ k, emb k (x₀ k) = Z k) {Λw Law : ℝ} (hΛw : 0 ≤ Λw) (hLaw : 0 ≤ Law) :
    ∑ k, (Λw * ‖fderiv ℝ (fun x => flowAt Zf w' t (Function.update Z k (emb k x) i)) (x₀ k)‖ *
        ‖Ψ Z‖ + Law * ‖fderiv ℝ (fun x => Ψ (Function.update Z k (emb k x))) (x₀ k)‖) ≤
      Λw * L * ‖Ψ Z‖ +
        Law * ∑ k, ‖(fderiv ℝ (fun p : Phase d => Ψ (Function.update Z k p)) (Z k)).comp Lemb‖ := by
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  · calc ∑ k, Λw * ‖fderiv ℝ (fun x => flowAt Zf w' t (Function.update Z k (emb k x) i)) (x₀ k)‖ *
          ‖Ψ Z‖ ≤ ∑ k, Λw * (if k = i then L else 0) * ‖Ψ Z‖ :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (fderiv_zf_le hL0 hDf hL Z i k w' t (hemb k) hLemb (x₀ k)) hΛw) (norm_nonneg _)
      _ = Λw * L * ‖Ψ Z‖ := by
          simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            if_true]
  · rw [fderiv_bf_eq Z k (hΨ k) (hemb k) (hx₀ k)]

/-- Summing calm constants against a per-time majorant. -/
theorem calm_sum_finish {N : ℕ} (mF : Fin N → ℝ → ℝ) (Gm : ℝ → ℝ) {u t c X ε : ℝ} (hut : u ≤ t)
    (hmi : ∀ k, IntervalIntegrable (mF k) volume u t) (hGi : IntervalIntegrable Gm volume u t)
    (hpt : ∀ w' ∈ Icc u t, ∑ k, mF k w' ≤ c * Gm w') (hX : ∫ w' in u..t, Gm w' ≤ X)
    (hc : 0 ≤ c) :
    ∑ k, ((∫ w' in u..t, mF k w') + ε) ≤ c * X + N * ε := by
  rw [Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum fun k _ => hmi k,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsi : IntervalIntegrable (fun w' => ∑ k, mF k w') volume u t := by
    have h := IntervalIntegrable.sum (μ := volume) (a := u) (b := t) Finset.univ fun k _ => hmi k
    convert h using 1
    funext w'
    simp [Finset.sum_apply]
  have h1 : ∫ w' in u..t, ∑ k, mF k w' ≤ ∫ w' in u..t, c * Gm w' :=
    intervalIntegral.integral_mono_on hut hsi (hGi.const_mul c) hpt
  rw [intervalIntegral.integral_const_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left hX hc]

end Tmpl

end KineticRiesz.Impl.LaneC.ShiftsAux
