import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.Iteration

/-!
# Local existence on a short interval (conditional on the field-`C¹` shape)

supporting estimate `g_local_existence` (partial; route: `C⁰` contraction of the iterates (4.35)).

* The fields and densities of the iterates converge uniformly on `[0, T]` to those of the limit
  `iterLim c f₀ T`; the limit field is an `IsLipSpaceField` after clamping in time.
* `iterLim_eq_flow_of_fieldC1Lip`: the limit is a fixed point, `u = f₀ ∘ (X, V)(0, t, ·)` along
  the characteristics of its own field (Grönwall comparison of flows).
* `local_existence_of_fieldC1Lip` (**conditional helper**): with the forwarded field-`C¹` shape
  for Lipschitz densities (`hF1`, UPDATE 3 of `ConsumedEstimates.md`, verbatim) the limit field is
  `C¹`, and there is `T > 0` depending only on `(c, R₀, M₀, L₀)` such that every datum with
  support radius `R₀`, sup `M₀` and Lipschitz constant `L₀` has a `C¹` field `E` with
  `E = c (K * ρ_F)` on `[0, T]`, `F = f₀ ∘` (flow of `E`); `F` keeps support radius `2 R₀ + 1`,
  sup `M₀`, Lipschitz constant `2 L₀` on `[0, T]`.
* `local_existence_frozenForm_of_fieldC1Lip`: the same in the frozen-class form on `[0, T]`.

Neither helper discharges `hF1`; they do NOT close `g_local_existence`.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal

section Helpers

theorem tendsto_div_two_pow (A : ℝ) : Tendsto (fun n : ℕ => A / 2 ^ n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul A
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [one_div_pow, mul_one_div]

theorem tendstoUniformlyOn_of_le_div_two_pow {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {f : α → β} {s : Set α} {A : ℝ}
    (h : ∀ n, ∀ x ∈ s, dist (f x) (F n x) ≤ A / 2 ^ n) : TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_div_two_pow A).eventually (gt_mem_nhds hε)] with n hn x hx
  exact (h n x hx).trans_lt hn

theorem tendsto_of_le_div_two_pow {β : Type*} [PseudoMetricSpace β] {x : ℕ → β} {a : β} {A : ℝ}
    (h : ∀ n, dist (x n) a ≤ A / 2 ^ n) : Tendsto x atTop (𝓝 a) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h (tendsto_div_two_pow A))

/-- Grönwall comparison of the flows of two Lipschitz fields, backward from `t` to `0`. -/
theorem IsLipField.norm_flow_sub_flow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : ℝ → E → E} (hf₁ : IsLipField f₁) (hf₂ : IsLipField f₂)
    {K : ℝ≥0} {ε t : ℝ} (ht : 0 ≤ t) (hε0 : 0 ≤ ε)
    (hK : ∀ s ∈ Icc 0 t, LipschitzWith K (f₁ s))
    (hε : ∀ s ∈ Icc 0 t, ∀ x, ‖f₁ s x - f₂ s x‖ ≤ ε) (z : E) :
    ‖hf₁.flow t z 0 - hf₂.flow t z 0‖ ≤ ε * t * Real.exp (K * t) := by
  have ht0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hgr := norm_le_gronwallBound_Icc (γ := fun s => hf₁.flow t z s - hf₂.flow t z s)
    (γ' := fun s => f₁ s (hf₁.flow t z s) - f₂ s (hf₂.flow t z s))
    (δ := 0) (K := K) (ε := ε) htt
    (fun s _ => ((hf₁.hasDerivAt_flow t z s).sub (hf₂.hasDerivAt_flow t z s)).hasDerivWithinAt)
    (by simp)
    (fun s hs => by
      have e : f₁ s (hf₁.flow t z s) - f₂ s (hf₂.flow t z s) =
          (f₁ s (hf₁.flow t z s) - f₁ s (hf₂.flow t z s)) +
          (f₁ s (hf₂.flow t z s) - f₂ s (hf₂.flow t z s)) := by abel
      rw [e]
      have h1 : ‖f₁ s (hf₁.flow t z s) - f₁ s (hf₂.flow t z s)‖ ≤
          K * ‖hf₁.flow t z s - hf₂.flow t z s‖ := by
        have := (hK s hs).dist_le_mul (hf₁.flow t z s) (hf₂.flow t z s)
        rwa [dist_eq_norm, dist_eq_norm] at this
      exact (norm_add_le _ _).trans (add_le_add h1 (hε s hs _))) 0 ht0
  have hb := gronwallBound_le_mul_exp (δ := 0) (x := |0 - t|) hε0 K.2
  rw [zero_sub, abs_neg, abs_of_nonneg ht, zero_add] at hb
  rw [zero_sub, abs_neg, abs_of_nonneg ht] at hgr
  exact hgr.trans hb

end Helpers

section Limit

variable {c : ℝ} {f₀ : Phase → ℝ} {R₀ M₀ L₀ Rs Ls T : ℝ}
  (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
    ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
    (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
    (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
    ∃ DE : ℝ → Space → Space →L[ℝ] Space,
      (∀ t ∈ Icc 0 T, ∀ x,
        HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
      ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
  (hd : IsDatum f₀ R₀ M₀ L₀) (hM₀0 : 0 ≤ M₀) (hL₀0 : 0 ≤ L₀) (hLs0 : 0 ≤ Ls)
  (hRs : R₀ ≤ Rs) (hLs : L₀ ≤ Ls) (hT : 0 ≤ T)
  (hTR : R₀ + T * (R₀ + iterFieldBound c M₀ Rs * T) ≤ Rs)
  (hTV : R₀ + iterFieldBound c M₀ Rs * T ≤ Rs)
  (hTL : L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ Ls)
  (hθ : L₀ * (|c| * (cBallVol Rs * kernelConst (Rs + 1))) * T *
    Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ 1 / 2)
include hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ

theorem iterLim_density_le_of_fieldC1Lip (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space) :
    |spatialDensity (iterSeq c f₀ T n) t y - spatialDensity (iterLim c f₀ T) t y| ≤
      4 * M₀ * cBallVol Rs / 2 ^ n := by
  obtain ⟨hu, huM, huL⟩ :=
    iterSeq_invariant_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL n
  have hU := iterLim_isLipBounded_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ
  have := density_diff_le (hu.isLipBounded huM hLs0 huL) hU ht ht (fun z =>
    (iterSeq_tendsto_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ ht z).2 n) y
  exact this.trans_eq (by ring)

theorem iterLim_field_le_of_fieldC1Lip (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    ‖coulombField (iterSeq c f₀ T n) t x - coulombField (iterLim c f₀ T) t x‖ ≤
      4 * M₀ * (cBallVol Rs * kernelConst (Rs + 1)) / 2 ^ n := by
  obtain ⟨hu, huM, huL⟩ :=
    iterSeq_invariant_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL n
  have hU := iterLim_isLipBounded_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ
  have := field_diff_le' (hu.isLipBounded huM hLs0 huL) hU ht ht (fun z =>
    (iterSeq_tendsto_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ ht z).2 n) x
  exact this.trans_eq (by ring)

theorem continuousOn_iterLim_field_of_fieldC1Lip (x : Space) :
    ContinuousOn (fun t => coulombField (iterLim c f₀ T) t x) (Icc 0 T) := by
  refine (tendstoUniformlyOn_of_le_div_two_pow
    (F := fun n t => coulombField (iterSeq c f₀ T n) t x)
    (A := 4 * M₀ * (cBallVol Rs * kernelConst (Rs + 1))) fun n t ht => ?_).continuousOn
    (Frequently.of_forall fun n => ?_)
  · rw [dist_eq_norm, norm_sub_rev]
    exact iterLim_field_le_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ n ht x
  · exact (iterSeq_invariant_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL
      n).1.continuousOn_field x

theorem continuousOn_iterLim_density_of_fieldC1Lip :
    ContinuousOn (uncurry (spatialDensity (iterLim c f₀ T))) (Icc 0 T ×ˢ univ) := by
  refine (tendstoUniformlyOn_of_le_div_two_pow
    (F := fun n => uncurry (spatialDensity (iterSeq c f₀ T n)))
    (A := 4 * M₀ * cBallVol Rs) fun n p hp => ?_).continuousOn
    (Frequently.of_forall fun n => ?_)
  · rw [Real.dist_eq, abs_sub_comm]
    exact iterLim_density_le_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ n
      hp.1 p.2
  · exact (iterSeq_invariant_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL
      n).1.continuousOn_density

/-- The clamped field of the limit, with an explicit Lipschitz constant. -/
theorem lipschitzWith_clampField_iterLim_of_fieldC1Lip (s : ℝ) :
    LipschitzWith (‖c‖₊ * Real.toNNReal (iterFieldLip Ls Rs))
      (clampField c (iterLim c f₀ T) T s) := by
  have hU := iterLim_isLipBounded_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ
  have hLE0 : 0 ≤ iterFieldLip Ls Rs := by
    unfold iterFieldLip; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
    positivity
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  simp only [clampField, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm,
    Real.coe_toNNReal _ hLE0]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hU.field_lipschitz' (clamp_mem hT s) x x') (norm_nonneg c)

theorem isLipSpaceField_iterLim_of_fieldC1Lip :
    IsLipSpaceField (clampField c (iterLim c f₀ T) T) := by
  have hlip := lipschitzWith_clampField_iterLim_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT
    hTR hTV hTL hθ
  refine ⟨?_, fun _ => ⟨_, fun t _ => hlip t⟩⟩
  refine continuous_prod_of_continuous_lipschitzWith' _ _ (fun s => hlip s) fun x => ?_
  have hcl : Continuous fun s : ℝ => max 0 (min T s) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact ((continuousOn_iterLim_field_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ
    x).comp_continuous hcl (clamp_mem hT)).const_smul c

/-- The limit is a fixed point of the iteration: `u(t, z) = f₀((X, V)(0, t, z))` along the
characteristics of its own (clamped) field. -/
theorem iterLim_eq_flow_of_fieldC1Lip
    (hL : IsLipField (charField (clampField c (iterLim c f₀ T) T))) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : Phase) : iterLim c f₀ T t z = f₀ (hL.flow t z 0) := by
  have hinv := iterSeq_invariant_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL
  have hU := iterLim_isLipBounded_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ
  have hLE0 : 0 ≤ iterFieldLip Ls Rs := by
    unfold iterFieldLip; have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1)
    positivity
  set K := 1 + |c| * iterFieldLip Ls Rs with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hKlip : ∀ s, LipschitzWith (Real.toNNReal K)
      (charField (clampField c (iterLim c f₀ T) T) s) := fun s =>
    lipschitzWith_charField (mul_nonneg (abs_nonneg c) hLE0) fun x x' => by
      simp only [clampField, ← smul_sub, norm_smul, Real.norm_eq_abs]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hU.field_lipschitz' (clamp_mem hT s) x x') (abs_nonneg c)
  set C₁ := cBallVol Rs * kernelConst (Rs + 1) with hC₁def
  have hC₁ : 0 ≤ C₁ := mul_nonneg (cBallVol_nonneg Rs) (kernelConst_nonneg _)
  have hn : ∀ n : ℕ, dist (iterSeq c f₀ T (n + 1) t z) (f₀ (hL.flow t z 0)) ≤
      L₀ * (|c| * (4 * M₀ * C₁)) * T * Real.exp (K * T) / 2 ^ n := by
    intro n
    have b := ((hinv n).1.isLipSpaceField_clampField hT c).isLipField
    have e : iterSeq c f₀ T (n + 1) t z = f₀ (b.flow t z 0) := by
      rw [iterSeq_succ, iterNext_eq b]
    rw [e, Real.dist_eq]
    have hε0 : 0 ≤ |c| * (4 * M₀ * C₁ / 2 ^ n) :=
      mul_nonneg (abs_nonneg c) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₀0) hC₁)
        (by positivity))
    have hcmp := hL.norm_flow_sub_flow_le b ht.1 hε0 (K := Real.toNNReal K) (fun s _ => hKlip s)
      (fun s hs x => by
        have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [charField, phase_sub, sub_self, clampField_of_mem hs']
        have hz : ‖phase 0 (c • coulombField (iterLim c f₀ T) s x.pos -
            c • coulombField (iterSeq c f₀ T n) s x.pos)‖ =
            ‖c • coulombField (iterLim c f₀ T) s x.pos -
              c • coulombField (iterSeq c f₀ T n) s x.pos‖ :=
          WithLp.norm_toLp_snd (p := 2) (α := Space) (y := _)
        rw [hz, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
        exact (iterLim_field_le_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ n
          hs' x.pos).trans_eq (by rw [hC₁def])) z
    rw [Real.coe_toNNReal _ hK0] at hcmp
    have hexp : Real.exp (K * t) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0)
    calc |f₀ (b.flow t z 0) - f₀ (hL.flow t z 0)| ≤ L₀ * ‖b.flow t z 0 - hL.flow t z 0‖ :=
          hd.lip _ _
      _ = L₀ * ‖hL.flow t z 0 - b.flow t z 0‖ := by rw [norm_sub_rev]
      _ ≤ L₀ * (|c| * (4 * M₀ * C₁ / 2 ^ n) * t * Real.exp (K * t)) :=
          mul_le_mul_of_nonneg_left hcmp hL₀0
      _ ≤ L₀ * (|c| * (4 * M₀ * C₁ / 2 ^ n) * T * Real.exp (K * T)) := by
          refine mul_le_mul_of_nonneg_left ?_ hL₀0
          exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hε0) hexp (Real.exp_pos _).le
            (mul_nonneg hε0 hT)
      _ = _ := by ring
  exact tendsto_nhds_unique
    ((iterSeq_tendsto_of_fieldC1Lip hF1 hd hM₀0 hL₀0 hLs0 hRs hLs hT hTR hTV hTL hθ ht z).1.comp
      (tendsto_add_atTop_nat 1)) (tendsto_of_le_div_two_pow hn)

end Limit

/-- **Local existence, conditional helper** (consumes `hF1`, the UPDATE-3 field-`C¹` shape for
Lipschitz densities, verbatim; does NOT close `g_local_existence`). There is `T > 0` depending
only on `(c, R₀, M₀, L₀)` such that every datum with support radius `R₀`, sup `M₀` and Lipschitz
constant `L₀` has a `C¹` spatial field `E` with `E = c (K * ρ_F)` on `[0, T]`, where
`F = f₀ ∘ (X, V)(0, ·, ·)` along the characteristics of `E`; on `[0, T]`, `F` has support radius
`2 R₀ + 1`, sup `M₀` and Lipschitz constant `2 L₀`. -/
theorem local_existence_of_fieldC1Lip (c : ℝ)
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    {R₀ M₀ L₀ : ℝ} (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) :
    ∃ T > 0, ∀ f₀ : Phase → ℝ, IsDatum f₀ R₀ M₀ L₀ →
      ∃ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space)
        (hE : IsC1SpaceField E DE),
        (∀ t ∈ Icc 0 T, ∀ x,
          E t x = c • coulombField (fun s z => f₀ (hE.isC1Field.lip.flow s z 0)) t x) ∧
        IsLipBounded (fun s z => f₀ (hE.isC1Field.lip.flow s z 0)) T (2 * R₀ + 1) M₀ (2 * L₀) := by
  set Rs := 2 * R₀ + 1 with hRsdef
  set Ls := 2 * L₀ with hLsdef
  have hLs0 : 0 ≤ Ls := by positivity
  obtain ⟨T₁, hT₁, hT₁'⟩ := exists_short_time c hR₀ (by linarith : R₀ < Rs) hM₀ hL₀ le_rfl hLs0
  set C := |c| * (cBallVol Rs * kernelConst (Rs + 1)) with hCdef
  have hC : 0 ≤ C := by
    have := cBallVol_nonneg Rs; have := kernelConst_nonneg (Rs + 1); positivity
  set a := C * Ls with hadef
  have ha : 0 ≤ a := mul_nonneg hC hLs0
  refine ⟨min T₁ (1 / (2 * (a + 1))), lt_min hT₁ (by positivity), fun f₀ hd => ?_⟩
  set T := min T₁ (1 / (2 * (a + 1))) with hTdef
  have hT0 : 0 ≤ T := le_min hT₁.le (by positivity)
  obtain ⟨hTR, hTV, hTL⟩ := hT₁' T ⟨hT0, min_le_left _ _⟩
  have hθ : L₀ * (|c| * (cBallVol Rs * kernelConst (Rs + 1))) * T *
      Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T) ≤ 1 / 2 := by
    have hTa : T ≤ 1 / (2 * (a + 1)) := min_le_right _ _
    have h1 : (a + 1) * T ≤ 1 / 2 := by
      calc (a + 1) * T ≤ (a + 1) * (1 / (2 * (a + 1))) :=
            mul_le_mul_of_nonneg_left hTa (by linarith)
        _ = 1 / 2 := by field_simp
    calc _ = C * T * (L₀ * Real.exp ((1 + |c| * iterFieldLip Ls Rs) * T)) := by
          rw [hCdef]; ring
      _ ≤ C * T * Ls := mul_le_mul_of_nonneg_left hTL (mul_nonneg hC hT0)
      _ = a * T := by rw [hadef]; ring
      _ ≤ (a + 1) * T := by nlinarith
      _ ≤ 1 / 2 := h1
  have hRs : R₀ ≤ Rs := by linarith
  have hLs : L₀ ≤ Ls := by linarith
  have hU := iterLim_isLipBounded_of_fieldC1Lip hF1 hd hM₀ hL₀ hLs0 hRs hLs hT0 hTR hTV hTL hθ
  have hL := isLipSpaceField_iterLim_of_fieldC1Lip hF1 hd hM₀ hL₀ hLs0 hRs hLs hT0 hTR hTV hTL hθ
  obtain ⟨DE, hDE, hDEc⟩ := hF1 (spatialDensity (iterLim c f₀ T)) T Rs (M₀ * cBallVol Rs)
    (Ls * cBallVol Rs) hT0
    (continuousOn_iterLim_density_of_fieldC1Lip hF1 hd hM₀ hL₀ hLs0 hRs hLs hT0 hTR hTV hTL hθ)
    (fun t ht y hy => hU.density_support ht hy) (fun t ht y => hU.density_bound ht y)
    (fun t ht y y' => hU.density_lipschitz ht y y')
  have hE : IsC1SpaceField (clampField c (iterLim c f₀ T) T)
      (fun s x => c • DE (max 0 (min T s)) x) := by
    refine ⟨hL, fun s x => (hDE _ (clamp_mem hT0 s) x).const_smul c, ?_⟩
    have hcl : Continuous fun p : ℝ × Space => (max 0 (min T p.1), p.2) :=
      (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
    exact (hDEc.comp_continuous hcl fun p => ⟨clamp_mem hT0 p.1, trivial⟩).const_smul c
  have hfix : ∀ t ∈ Icc 0 T, ∀ z, f₀ (hE.isC1Field.lip.flow t z 0) = iterLim c f₀ T t z :=
    fun t ht z => (iterLim_eq_flow_of_fieldC1Lip hF1 hd hM₀ hL₀ hLs0 hRs hLs hT0 hTR hTV hTL hθ
      hE.isC1Field.lip ht z).symm
  refine ⟨_, _, hE, fun t ht x => ?_, ⟨fun t ht x v hne => ?_, fun t ht z => ?_, hU.lip_nonneg,
    fun t ht z z' => ?_⟩⟩
  · rw [clampField_of_mem ht]
    simp only [coulombField, spatialDensity, hfix t ht]
  · exact hU.support t ht x v (by rwa [← hfix t ht])
  · simp only [hfix t ht]
    exact hU.bound t ht z
  · simp only [hfix t ht]
    exact hU.lip t ht z z'

/-- **Local existence in the frozen-class form on `[0, T]`, conditional helper** (consumes `hF1`
verbatim; does NOT close `g_local_existence`): the frozen conjuncts of
`IsC1VlasovPoissonSolution c f₀ F` (`C¹` on `[0, ∞) × ℝ⁶`, initial datum, and, for `t ∈ [0, T]`,
the two integrability conjuncts and the equation), with the bounds of
`local_existence_of_fieldC1Lip`. -/
theorem local_existence_frozenForm_of_fieldC1Lip (c : ℝ)
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ))
    {R₀ M₀ L₀ : ℝ} (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) :
    ∃ T > 0, ∀ f₀ : Phase → ℝ, IsDatum f₀ R₀ M₀ L₀ →
      ∃ F : ℝ → Phase → ℝ,
        ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) ∧
        F 0 = f₀ ∧
        (∀ t ∈ Icc 0 T, ∀ x, Integrable fun v => F t (phase x v)) ∧
        (∀ t ∈ Icc 0 T, ∀ x, Integrable fun y => spatialDensity F t y • coulombForce (x - y)) ∧
        (∀ t ∈ Icc 0 T, ∀ x v,
          fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
            (1, phase v (c • coulombField F t x)) = 0) ∧
        IsLipBounded F T (2 * R₀ + 1) M₀ (2 * L₀) := by
  obtain ⟨T, hT, hloc⟩ := local_existence_of_fieldC1Lip c hF1 hR₀ hM₀ hL₀
  refine ⟨T, hT, fun f₀ hd => ?_⟩
  obtain ⟨E, DE, hE, hEq, hU⟩ := hloc f₀ hd
  obtain ⟨hC, hinit, heq⟩ := hE.linearVlasov hd.contDiff
  refine ⟨_, hC, hinit, fun t ht x => hU.integrable_slice ht x,
    fun t ht x => hU.field_integrable ht x, fun t ht x v => ?_, hU⟩
  have := heq t ht.1 x v
  rwa [hEq t ht x] at this

end TerminalFieldCoulomb.Glassey
