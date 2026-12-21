module

public import KineticRiesz.Impl.LaneC.ShiftsAdd
public import KineticRiesz.Impl.LaneC.ShiftsPointwise
public import KineticRiesz.Impl.LaneC.LemFieldderMean

/-!
# S3/S4 generic tools (eq:UD, eq:ED, l.1959-2020)

* `calm_of_hasFDerivAt`: a derivative at a point gives a pointwise upper-Lipschitz (calm) bound with
  constant `‖D‖ + ε` (U5).
* `blk_le`: the chain-rule block bound of l.1966-1968:
  `H‖∂ₓ(Ψ∘Z)‖ + ‖∂ᵥ(Ψ∘Z)‖ ≤ (2Λ + Cq)(H‖∂ₓΨ‖ + ‖∂ᵥΨ‖)` when `‖DZ‖ ≤ Λ`, `‖∂ᵥX‖ ≤ Cq H`, `H ≤ 1`.
* `blk_integral_le`: the same weighted block norm commutes with integrals (upper bound).
* `Ksharp_D1`/`Ksharp_D2_eq`: the partial derivatives of `K♮` in either point, with the pointwise
  majorant `H‖∂ₓK♮‖ + ‖∂ᵥK♮‖ ≤ C g` (l.1880) in the form consumed by U4.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **U5.** A Fréchet derivative at `x₀` gives the calm bound `‖F x - F x₀‖ ≤ (‖D‖+ε)‖x-x₀‖` near `x₀`. -/
theorem calm_of_hasFDerivAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V} {D : E →L[ℝ] V} {x₀ : E}
    (hF : HasFDerivAt F D x₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ‖F x - F x₀‖ ≤ (‖D‖ + ε) * ‖x - x₀‖ := by
  filter_upwards [hF.isLittleO.def hε] with x hx
  calc ‖F x - F x₀‖ = ‖(F x - F x₀ - D (x - x₀)) + D (x - x₀)‖ := by rw [sub_add_cancel]
    _ ≤ ε * ‖x - x₀‖ + ‖D‖ * ‖x - x₀‖ := norm_add_le_of_le hx (D.le_opNorm _)
    _ = (‖D‖ + ε) * ‖x - x₀‖ := by ring

/-- Calm bound in the position of label `k` from a derivative of the phase update. -/
theorem calmX_of_hasFDerivAt {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Config d N → V} {Z : Config d N} {k : Fin N} {D : Phase d →L[ℝ] V}
    (hF : HasFDerivAt (fun p : Phase d => F (Function.update Z k p)) D (Z k)) {ε : ℝ} (hε : 0 < ε) :
    CalmX F Z k (‖D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ + ε) := by
  have h1 : HasFDerivAt (fun x : Pos d => F (updX Z k x))
      (D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))) (Z k).1 := by
    have hp : HasFDerivAt (fun x : Pos d => (x, (Z k).2))
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) (Z k).1 :=
      hasFDerivAt_prodMk_left (𝕜 := ℝ) (Z k).1 (Z k).2
    have hF' : HasFDerivAt (fun p : Phase d => F (Function.update Z k p)) D ((Z k).1, (Z k).2) := hF
    exact hF'.comp (Z k).1 hp
  have e : F Z = F (updX Z k (Z k).1) := by simp [updX]
  unfold CalmX
  rw [e]
  exact calm_of_hasFDerivAt h1 hε

/-- Calm bound in the velocity of label `k` from a derivative of the phase update. -/
theorem calmV_of_hasFDerivAt {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Config d N → V} {Z : Config d N} {k : Fin N} {D : Phase d →L[ℝ] V}
    (hF : HasFDerivAt (fun p : Phase d => F (Function.update Z k p)) D (Z k)) {ε : ℝ} (hε : 0 < ε) :
    CalmV F Z k (‖D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ + ε) := by
  have h1 : HasFDerivAt (fun v : Pos d => F (updV Z k v))
      (D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) (Z k).2 := by
    have hp : HasFDerivAt (fun v : Pos d => ((Z k).1, v))
        (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) (Z k).2 :=
      hasFDerivAt_prodMk_right (𝕜 := ℝ) (Z k).1 (Z k).2
    have hF' : HasFDerivAt (fun p : Phase d => F (Function.update Z k p)) D ((Z k).1, (Z k).2) := hF
    exact hF'.comp (Z k).2 hp
  have e : F Z = F (updV Z k (Z k).2) := by simp [updV]
  unfold CalmV
  rw [e]
  exact calm_of_hasFDerivAt h1 hε

/-- The weighted block norm `H‖D∘inl‖ + ‖D∘inr‖` of a linear map on phase space. -/
@[expose] def blkN {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H : ℝ)
    (D : Phase d →L[ℝ] V) : ℝ :=
  H * ‖D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
    ‖D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖

theorem blkN_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : ℝ} (hH : 0 ≤ H)
    (D : Phase d →L[ℝ] V) : 0 ≤ blkN H D := by
  unfold blkN; positivity

theorem apply_eq_blk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Phase d →L[ℝ] V) (y : Phase d) :
    D y = D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) y.1 +
      D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) y.2 := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  simp

/-- **Chain-rule block bound (l.1966-1968).** -/
theorem blk_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Phase d →L[ℝ] V)
    (A : Phase d →L[ℝ] Phase d) {Λ Cq H : ℝ} (hΛ : 0 ≤ Λ) (hCq : 0 ≤ Cq) (hA : ‖A‖ ≤ Λ)
    (hq : ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))‖ ≤ Cq * H)
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    blkN H (D.comp A) ≤ (2 * Λ + Cq) * blkN H D := by
  set a := D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
  set b := D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hx : ‖(D.comp A).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ ≤ (‖a‖ + ‖b‖) * Λ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [apply_eq_blk D]
    have hy : ‖A (x, 0)‖ ≤ Λ * ‖x‖ := by
      refine (A.le_opNorm _).trans ?_
      have : ‖((x, 0) : Phase d)‖ = ‖x‖ := by simp [Prod.norm_def]
      rw [this]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    have h1 : ‖(A (x, 0)).1‖ ≤ Λ * ‖x‖ := (norm_fst_le _).trans hy
    have h2 : ‖(A (x, 0)).2‖ ≤ Λ * ‖x‖ := (norm_snd_le _).trans hy
    calc ‖a (A (x, 0)).1 + b (A (x, 0)).2‖ ≤ ‖a‖ * ‖(A (x, 0)).1‖ + ‖b‖ * ‖(A (x, 0)).2‖ :=
          norm_add_le_of_le (a.le_opNorm _) (b.le_opNorm _)
      _ ≤ ‖a‖ * (Λ * ‖x‖) + ‖b‖ * (Λ * ‖x‖) := by gcongr
      _ = (‖a‖ + ‖b‖) * Λ * ‖x‖ := by ring
  have hv : ‖(D.comp A).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖ ≤
      ‖a‖ * (Cq * H) + ‖b‖ * Λ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [apply_eq_blk D]
    have hy : ‖A (0, v)‖ ≤ Λ * ‖v‖ := by
      refine (A.le_opNorm _).trans ?_
      have : ‖((0, v) : Phase d)‖ = ‖v‖ := by simp [Prod.norm_def]
      rw [this]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    have h1 : ‖(A (0, v)).1‖ ≤ Cq * H * ‖v‖ := by
      have := ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        (A.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))).le_opNorm v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst'] at this
      exact this.trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    have h2 : ‖(A (0, v)).2‖ ≤ Λ * ‖v‖ := (norm_snd_le _).trans hy
    calc ‖a (A (0, v)).1 + b (A (0, v)).2‖ ≤ ‖a‖ * ‖(A (0, v)).1‖ + ‖b‖ * ‖(A (0, v)).2‖ :=
          norm_add_le_of_le (a.le_opNorm _) (b.le_opNorm _)
      _ ≤ ‖a‖ * (Cq * H * ‖v‖) + ‖b‖ * (Λ * ‖v‖) := by gcongr
      _ = (‖a‖ * (Cq * H) + ‖b‖ * Λ) * ‖v‖ := by ring
  unfold blkN
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  calc H * ‖(D.comp A).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))‖ +
        ‖(D.comp A).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))‖
      ≤ H * ((‖a‖ + ‖b‖) * Λ) + (‖a‖ * (Cq * H) + ‖b‖ * Λ) := by gcongr
    _ ≤ (2 * Λ + Cq) * (H * ‖a‖ + ‖b‖) := by
        have : H * ‖b‖ * Λ ≤ ‖b‖ * Λ := by
          have := mul_le_mul_of_nonneg_right hH1 (mul_nonneg hb hΛ); nlinarith
        nlinarith [mul_nonneg (mul_nonneg hH0 ha) hΛ, mul_nonneg hb hΛ,
          mul_nonneg (mul_nonneg hH0 ha) hCq, mul_nonneg hb hCq]

/-- The weighted block norm under a linear map applied after (`‖ψ‖ ≤ c`). -/
theorem blkN_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : ℝ} (hH : 0 ≤ H)
    (c : ℝ) (D : Phase d →L[ℝ] V) : blkN H (c • D) = |c| * blkN H D := by
  unfold blkN
  simp only [ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs]
  ring

theorem blkN_add_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : ℝ} (hH : 0 ≤ H)
    (D D' : Phase d →L[ℝ] V) : blkN H (D + D') ≤ blkN H D + blkN H D' := by
  unfold blkN
  simp only [ContinuousLinearMap.add_comp]
  have h1 := norm_add_le (D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))
    (D'.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))
  have h2 := norm_add_le (D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))
    (D'.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))
  nlinarith [mul_le_mul_of_nonneg_left h1 hH]

theorem blkN_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : ℝ} (hH : 0 ≤ H)
    (D D' : Phase d →L[ℝ] V) : blkN H (D - D') ≤ blkN H D + blkN H D' := by
  rw [sub_eq_add_neg]
  refine (blkN_add_le hH _ _).trans (le_of_eq ?_)
  rw [← neg_one_smul ℝ D', blkN_smul hH]
  simp

theorem blkN_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : ℝ} (hH : 0 ≤ H)
    (D : Phase d →L[ℝ] V) : blkN H (-D) = blkN H D := by
  rw [← neg_one_smul ℝ D, blkN_smul hH]
  simp

theorem blkN_sum_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : ℝ} (hH : 0 ≤ H)
    {ι : Type*} (S : Finset ι) (D : ι → Phase d →L[ℝ] V) :
    blkN H (∑ m ∈ S, D m) ≤ ∑ m ∈ S, blkN H (D m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [blkN]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (blkN_add_le hH _ _).trans (by linarith)

/-- The weighted block norm of an integral is at most the integral of the block norms. -/
theorem blkN_integral_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {H : ℝ} (hH : 0 ≤ H)
    {G : α → Phase d →L[ℝ] V} (hG : Integrable G μ) :
    blkN H (∫ y, G y ∂μ) ≤ ∫ y, blkN H (G y) ∂μ := by
  set Lx : (Phase d →L[ℝ] V) →L[ℝ] (Pos d →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) V).flip (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
  set Lv : (Phase d →L[ℝ] V) →L[ℝ] (Pos d →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) V).flip (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have ex : ∀ D : Phase d →L[ℝ] V, Lx D = D.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) :=
    fun D => rfl
  have ev : ∀ D : Phase d →L[ℝ] V, Lv D = D.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) :=
    fun D => rfl
  have hx : Integrable (fun y => Lx (G y)) μ := Lx.integrable_comp hG
  have hv : Integrable (fun y => Lv (G y)) μ := Lv.integrable_comp hG
  unfold blkN
  rw [← ex, ← ev, ← Lx.integral_comp_comm hG, ← Lv.integral_comp_comm hG]
  simp_rw [← ex, ← ev]
  rw [integral_add (hx.norm.const_mul H) hv.norm, integral_const_mul]
  gcongr
  · exact norm_integral_le_integral_norm _
  · exact norm_integral_le_integral_norm _

/-! ### Partial derivatives of `K♮` -/

section Ksharp

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}

/-- `K♮` depends only on the difference of its arguments. -/
theorem Ksharp_translate (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ) (z z' c : Phase d) :
    Ksharp K χ r₀ M N δ H α (z + c) (z' + c) = Ksharp K χ r₀ M N δ H α z z' := by
  have h1 : (z + c).1 - (z' + c).1 = z.1 - z'.1 := by simp only [Prod.fst_add]; abel
  have h2 : (z + c).2 - (z' + c).2 = z.2 - z'.2 := by simp only [Prod.snd_add]; abel
  simp only [Ksharp, h1, h2]

/-- Derivative of `K♮` in the first point. -/
@[expose] def KD1 (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ) (z z' : Phase d) :
    Phase d →L[ℝ] Pos d :=
  fderiv ℝ (fun y => Ksharp K χ r₀ M N δ H α y z') z

theorem Ksharp_hasFDerivAt_fst (hχ : IsRadialCutoff χ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) (z z' : Phase d) :
    HasFDerivAt (fun y => Ksharp K χ r₀ M N δ H α y z') (KD1 K χ r₀ M N δ H α z z') z := by
  have hJ := (LemFieldderAux.Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).differentiable (by norm_num)
  have h := (hJ (z, z')).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z z')
  have : DifferentiableAt ℝ (fun y => Ksharp K χ r₀ M N δ H α y z') z := h.differentiableAt
  exact this.hasFDerivAt

/-- `KD1` is the first-slot block of the joint derivative. -/
theorem KD1_eq (hχ : IsRadialCutoff χ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) (z z' : Phase d) :
    KD1 K χ r₀ M N δ H α z z' =
      (fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) (z, z')).comp
        (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)) := by
  have hJ := (LemFieldderAux.Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).differentiable (by norm_num)
  have h := (hJ (z, z')).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z z')
  exact h.fderiv

/-- Derivative of `K♮` in the second point: `∂_{z'}K♮(z,z') = -∂_zK♮(z,z')`. -/
theorem Ksharp_hasFDerivAt_snd (hχ : IsRadialCutoff χ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) (z z' : Phase d) :
    HasFDerivAt (fun y => Ksharp K χ r₀ M N δ H α z y) (-KD1 K χ r₀ M N δ H α z z') z' := by
  have e : (fun y => Ksharp K χ r₀ M N δ H α z y) =
      fun y => Ksharp K χ r₀ M N δ H α (z + z' - y) z' := by
    funext y
    rw [← Ksharp_translate K χ r₀ M N δ H α (z + z' - y) z' (y - z')]
    congr 1 <;> abel
  rw [e]
  have h1 : HasFDerivAt (fun y : Phase d => z + z' - y) (-ContinuousLinearMap.id ℝ (Phase d)) z' :=
    (hasFDerivAt_id z').const_sub (z + z')
  have h2 := Ksharp_hasFDerivAt_fst hχ hK2 hr₀ hM N δ H α (z + z' - z') z'
  have := h2.comp z' h1
  rw [show z + z' - z' = z by abel] at this
  simpa [Function.comp_def] using this

/-- **Pointwise majorant for the partials (l.1880)**: `H‖∂ₓK♮‖ + ‖∂ᵥK♮‖ ≤ C g`. -/
theorem KD1_blk_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) {α r₀ : ℝ} (hαs : 1 + s ≤ α)
    (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N δ H M : ℝ, 0 < N → 0 < H → 0 < M → ∀ z z' : Phase d,
      H * ‖Ksharp K χ r₀ M N δ H α z z'‖ + blkN H (KD1 K χ r₀ M N δ H α z z') ≤
        C * gMaj N δ H α M r₀ z z' := by
  obtain ⟨C, hC, hb⟩ := Ksharp_pointwise_le hd hs hKreg hK hχ hαs hr₀
  refine ⟨C, hC, fun N δ H M hN hH hM z z' => ?_⟩
  have hD := Ksharp_hasFDerivAt_fst hχ hKreg hr₀ hM N δ H α z z'
  have hx : fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H α (x, z.2) z') z.1 =
      (KD1 K χ r₀ M N δ H α z z').comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) := by
    have hD' : HasFDerivAt (fun y => Ksharp K χ r₀ M N δ H α y z') (KD1 K χ r₀ M N δ H α z z')
        (z.1, z.2) := hD
    exact (hD'.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have hv : fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H α (z.1, v) z') z.2 =
      (KD1 K χ r₀ M N δ H α z z').comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := by
    have hD' : HasFDerivAt (fun y => Ksharp K χ r₀ M N δ H α y z') (KD1 K χ r₀ M N δ H α z z')
        (z.1, z.2) := hD
    exact (hD'.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
  have := hb N δ H M hN hH hM z z'
  rw [hx, hv] at this
  unfold blkN
  linarith

theorem continuous_KD1 (hχ : IsRadialCutoff χ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α : ℝ) :
    Continuous fun q : Phase d × Phase d => KD1 K χ r₀ M N δ H α q.1 q.2 := by
  have hJc := (LemFieldderAux.Ksharp_contDiff hχ hK2 hr₀ hM N δ H α).continuous_fderiv
    (by norm_num)
  have e : (fun q : Phase d × Phase d => KD1 K χ r₀ M N δ H α q.1 q.2) = fun q =>
      (fderiv ℝ (fun q : Phase d × Phase d => Ksharp K χ r₀ M N δ H α q.1 q.2) q).comp
        (ContinuousLinearMap.inl ℝ (Phase d) (Phase d)) :=
    funext fun q => KD1_eq hχ hK2 hr₀ hM N δ H α q.1 q.2
  rw [e]
  exact hJc.clm_comp continuous_const

end Ksharp

end KineticRiesz.Impl.LaneC.ShiftsAux
