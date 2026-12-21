module

public import KineticRiesz.Impl.LaneC.LemFieldderParam

/-!
# lem:fieldder majorant: derivative bound for `v ↦ ∫ A(w, z(w,v)) b(w,v) dw`

Consumer: the majorant `|∂P_{ik}| ≤ C J'_{ik}` (l.2198-2212). The matrix `A` is only Lipschitz in
the state (PRD-33: the flow Jacobian is Lipschitz, `flowAt_jac_lip` / `flowAt_velJac_quant`), so we
bound `fderiv` (which is `0` where the integral is not differentiable) by
`∫ (Λ |D z| |b| + L_A |D b|)`, through uniform first-order expansions of `z` and `b` on a compact
time interval.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped Interval

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `H` has local difference quotients at most `I + ε` for every `ε > 0`, then
`‖fderiv H x₀‖ ≤ I` (also where `H` is not differentiable). -/
theorem norm_fderiv_le_of_eps {H : E → F} {x₀ : E} {I : ℝ} (hI : 0 ≤ I)
    (h : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ‖H x - H x₀‖ ≤ (I + ε) * ‖x - x₀‖) :
    ‖fderiv ℝ H x₀‖ ≤ I := by
  by_cases hd : DifferentiableAt ℝ H x₀
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact hd.hasFDerivAt.le_of_lip' (by positivity) (h ε hε)
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; exact hI

/-- Uniform first-order expansion of an `IsParamC1On` family on a compact time interval. -/
theorem IsParamC1On.unif_fo [FiniteDimensional ℝ E] {S : Set ℝ} {Ψ : ℝ → E → F}
    (h : IsParamC1On S Ψ) {a b : ℝ} (hab : uIcc a b ⊆ S) (v₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ w ∈ uIcc a b, ∀ v ∈ ball v₀ ρ,
      ‖Ψ w v - Ψ w v₀ - fderiv ℝ (Ψ w) v₀ (v - v₀)‖ ≤ ε * ‖v - v₀‖ := by
  obtain ⟨-, hd, hf⟩ := h
  have hK : IsCompact (uIcc a b ×ˢ closedBall v₀ 1) := isCompact_uIcc.prod (isCompact_closedBall _ _)
  have hKS : uIcc a b ×ˢ closedBall v₀ 1 ⊆ S ×ˢ (univ : Set E) := prod_mono hab (subset_univ _)
  have huc := hK.uniformContinuousOn_of_continuous (hf.mono hKS)
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun w hw v hv => ?_⟩
  have hsub : ball v₀ (min δ 1) ⊆ closedBall v₀ 1 :=
    (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have hbound : ∀ y ∈ ball v₀ (min δ 1), ‖fderiv ℝ (Ψ w) y - fderiv ℝ (Ψ w) v₀‖ ≤ ε := by
    intro y hy
    have hdist : dist ((w, y) : ℝ × E) (w, v₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _)
    have := hδu (w, y) ⟨hw, hsub hy⟩ (w, v₀) ⟨hw, mem_closedBall_self zero_le_one⟩ hdist
    rw [dist_eq_norm] at this
    exact this.le
  exact Convex.norm_image_sub_le_of_norm_fderiv_le' (fun y _ => hd w (hab hw) y)
    hbound (convex_ball _ _) (mem_ball_self (lt_min hδ one_pos)) hv

/-- Bound of a continuous function of time on `uIcc a b`. -/
theorem exists_bound_uIcc {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (uIcc a b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ uIcc a b, |g w| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg
  exact ⟨max B 0, le_max_right _ _, fun w hw => (hB w hw).trans (le_max_left _ _)⟩

/-- Slices of an `IsParamC1On` family at fixed state are continuous in time. -/
theorem IsParamC1On.cont_slice {S : Set ℝ} {Ψ : ℝ → E → F} (h : IsParamC1On S Ψ) {a b : ℝ}
    (hab : uIcc a b ⊆ S) (v : E) :
    ContinuousOn (fun w => Ψ w v) (uIcc a b) ∧ ContinuousOn (fun w => fderiv ℝ (Ψ w) v) (uIcc a b) :=
  ⟨h.1.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hab hw, mem_univ _⟩,
    h.2.2.comp (continuous_id.prodMk continuous_const).continuousOn fun w hw => ⟨hab hw, mem_univ _⟩⟩

/-- **Derivative bound for `v ↦ ∫_a^b A(w, z(w,v)) b(w,v) dw`** with `A` bounded by `L_A` and
`Λ`-Lipschitz in the state, and `z, b` `IsParamC1On`. -/
theorem norm_fderiv_integral_clm_le [FiniteDimensional ℝ E] {S : Set ℝ}
    {A : ℝ → G → (F →L[ℝ] F)} {zf : ℝ → E → G} {bf : ℝ → E → F} {La Λ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsub : uIcc a b ⊆ S) (hA : Continuous fun q : ℝ × G => A q.1 q.2)
    (hLa : ContinuousOn La (uIcc a b)) (hΛ : ContinuousOn Λ (uIcc a b))
    (hΛ0 : ∀ w ∈ uIcc a b, 0 ≤ Λ w)
    (hAb : ∀ w ∈ uIcc a b, ∀ z, ‖A w z‖ ≤ La w)
    (hAl : ∀ w ∈ uIcc a b, ∀ z z', ‖A w z - A w z'‖ ≤ Λ w * ‖z - z'‖)
    (hz : IsParamC1On S zf) (hb : IsParamC1On S bf) (v₀ : E) :
    ‖fderiv ℝ (fun v => ∫ w in a..b, A w (zf w v) (bf w v)) v₀‖ ≤
      ∫ w in a..b, (Λ w * ‖fderiv ℝ (zf w) v₀‖ * ‖bf w v₀‖ + La w * ‖fderiv ℝ (bf w) v₀‖) := by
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
  refine norm_fderiv_le_of_eps hI0 fun ε hε => ?_
  obtain ⟨Bz, -, hBz⟩ := exists_bound_uIcc hDz0.norm
  obtain ⟨Bb, -, hBb⟩ := exists_bound_uIcc hb0.norm
  obtain ⟨Bdb, hBdb0, hBdb⟩ := exists_bound_uIcc hDb0.norm
  obtain ⟨BLa, hBLa0, hBLa⟩ := exists_bound_uIcc hLa
  obtain ⟨BΛ, hBΛ0, hBΛ⟩ := exists_bound_uIcc hΛ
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

end KineticRiesz.Impl.LaneC.LemFieldderAux
