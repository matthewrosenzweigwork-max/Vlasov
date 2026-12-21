module

public import KineticRiesz.Impl.LaneC.ShiftsJ

/-!
# S2b (l.1957-1958, l.2017-2020): `good_add_sources`

"By eq:J one may now add up to ten arbitrary sources." Each added source contributes at most
`J^H/(N-1) ≤ C(1+log N)N^{-δ}` (eq:J, `Jmaj_div_clause`) to the near part and at most
`H^{1-α}(1 + c log N)/(N-1) ≤ 2(1 + c log N)N^{-δ-κ}` to the far part (`H^{-α} ≤ M^{-α}` and
`N^{-1}HM^{-α} = N^{-δ}δ_M ≤ N^{-δ-κ}`, l.1979-1981); ten of them fit in the slack.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

theorem exists_dyadic_lt {M : ℝ} (hM : 0 < M) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hM (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun m hm => lt_of_le_of_lt ?_ hn⟩
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, ← one_div]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm

theorem gFar_nonneg (H α r₀ : ℝ) (z z' : Phase d) : 0 ≤ gFar H α r₀ z z' := by
  unfold gFar
  refine tsum_nonneg fun m => ?_
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (posMaj_nonneg _ _)
  · exact le_rfl

/-- The far majorant is at most `#scales · H^{-α}` (`L > H`, `α ≥ 0`). -/
theorem gFar_le {N M K₀ H α r₀ : ℝ} (hN : 1 ≤ N) (hM0 : 0 < M) (hMK : N ^ (-K₀) ≤ M)
    (hMH : M ≤ H) (hα : 0 ≤ α) (z z' : Phase d) :
    gFar H α r₀ z z' ≤ (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α) := by
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM0
  have hH : 0 < H := hM0.trans_le hMH
  have e : gFar H α r₀ z z' = ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) := by
    unfold gFar
    rw [Finset.sum_filter]
    refine tsum_eq_sum fun m hm => ?_
    have hmn : n ≤ m := by simpa using hm
    rw [ite_eq_right_iff.2]
    exact fun h => absurd (hn m hmn) (not_lt.2 (hMH.trans h.1.le))
  rw [e]
  have hsub : (Finset.range n).filter
      (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) ⊆
      (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hMH.trans hm.2.1.le, hm.2.2⟩
  calc _ ≤ ∑ m ∈ (Finset.range n).filter
          (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀), H ^ (-α) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := (Finset.mem_filter.1 hm).2.1
        have h1 : ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) ≤ H ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hH hm'.le (by linarith)
        calc ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)
            ≤ ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * 1 :=
              mul_le_mul_of_nonneg_left (posMaj_le_one _ _) (Real.rpow_nonneg (by positivity) _)
          _ ≤ H ^ (-α) := by rw [mul_one]; exact h1
    _ = (((Finset.range n).filter
          (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀)).card : ℝ) *
          H ^ (-α) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hH.le _)
        exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (card_scales_le hN hMK n)

/-- `J_far ≤ H · #scales · H^{-α}`. -/
theorem Jfar_le {N M K₀ H α r₀ : ℝ} (hN : 1 ≤ N) (hM0 : 0 < M) (hMK : N ^ (-K₀) ≤ M)
    (hMH : M ≤ H) (hα : 0 ≤ α) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {t : ℝ} (ht : 0 ≤ t) (z z' : Phase d) :
    Jfar H α r₀ Zf t z z' ≤ H * ((max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α)) := by
  have hH : 0 < H := hM0.trans_le hMH
  have hB0 : 0 ≤ (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α) := by
    have : 0 ≤ Real.log N := Real.log_nonneg hN
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  unfold Jfar
  refine (Real.le_norm_self _).trans ?_
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (max K₀ 0 / Real.log 2 * Real.log N + 1) * H ^ (-α)) fun w _ => ?_).trans ?_
  · rw [Real.norm_of_nonneg (gFar_nonneg _ _ _ _ _)]
    exact gFar_le hN hM0 hMK hMH hα _ _
  · rw [mul_comm H]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    rw [abs_of_nonneg (by linarith [max_le (by linarith : t - H ≤ t) ht])]
    linarith [le_max_left (t - H) 0]

/-- `A (1 + log N) N^{-ε} ≤ 1` for all large `N`. -/
theorem eventually_log_mul_rpow_le (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A * (1 + Real.log N) * (N : ℝ) ^ (-ε) ≤ 1 := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hpos : 0 < |A| * (1 + 2 / ε) + 1 := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((ht.eventually (gt_mem_nhds (inv_pos.2 hpos))).and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h2
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : Real.log N ≤ (N : ℝ) ^ (ε / 2) / (ε / 2) :=
    Real.log_le_rpow_div hN0.le (by linarith)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hsplit : (N : ℝ) ^ (-ε) = (N : ℝ) ^ (-(ε / 2)) * (N : ℝ) ^ (-(ε / 2)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hq0 : 0 ≤ (N : ℝ) ^ (-(ε / 2)) := Real.rpow_nonneg hN0.le _
  have hq1 : (N : ℝ) ^ (-(ε / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hprod : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (-(ε / 2)) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have key : (1 + Real.log N) * (N : ℝ) ^ (-ε) ≤ (1 + 2 / ε) * (N : ℝ) ^ (-(ε / 2)) := by
    rw [hsplit]
    have : (1 + Real.log N) * (N : ℝ) ^ (-(ε / 2)) ≤ 1 + 2 / ε := by
      have h3 : Real.log N * (N : ℝ) ^ (-(ε / 2)) ≤ 2 / ε := by
        calc Real.log N * (N : ℝ) ^ (-(ε / 2))
            ≤ (N : ℝ) ^ (ε / 2) / (ε / 2) * (N : ℝ) ^ (-(ε / 2)) :=
              mul_le_mul_of_nonneg_right hlog hq0
          _ = 2 / ε := by rw [div_mul_eq_mul_div, hprod]; field_simp
      nlinarith
    nlinarith
  have hA : A * (1 + Real.log N) * (N : ℝ) ^ (-ε) ≤ |A| * ((1 + 2 / ε) * (N : ℝ) ^ (-(ε / 2))) := by
    rw [mul_assoc]
    have hnn : 0 ≤ (1 + Real.log N) * (N : ℝ) ^ (-ε) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hN0.le _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) hnn).trans
      (mul_le_mul_of_nonneg_left key (abs_nonneg A))
  refine hA.trans ?_
  have h1' : (N : ℝ) ^ (-(ε / 2)) * (|A| * (1 + 2 / ε) + 1) < 1 := by
    exact (mul_lt_mul_of_pos_right h1 hpos).trans_eq (inv_mul_cancel₀ hpos.ne')
  nlinarith [abs_nonneg A]

/-- Adding at most ten nonnegative summands of size `≤ b` (after normalisation). -/
theorem union_ten_le {ι : Type*} [DecidableEq ι] (A B : Finset ι) (g : ι → ℝ) (hg : ∀ k, 0 ≤ g k)
    {c a b : ℝ} (hc : 0 ≤ c) (hA : c * ∑ k ∈ A, g k ≤ a) (hB : ∀ k ∈ B, c * g k ≤ b)
    (hcard : B.card ≤ 10) (hb : 0 ≤ b) : c * ∑ k ∈ A ∪ B, g k ≤ a + 10 * b := by
  have h1 : ∑ k ∈ A ∪ B, g k ≤ ∑ k ∈ A, g k + ∑ k ∈ B, g k := by
    have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
    have h0 : 0 ≤ ∑ k ∈ A ∩ B, g k := Finset.sum_nonneg fun k _ => hg k
    linarith
  have h2 : c * ∑ k ∈ B, g k ≤ 10 * b := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hB).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

/-- **S2b (l.1957-1958, l.2017-2020).** Adding up to ten arbitrary (prescribed) sources keeps the good
event with slack factor `2`: "one may now add up to ten arbitrary sources". Here `Z'` agrees with `Z`
on `src`, and the added labels `extra` carry arbitrary values. -/
theorem good_add_sources (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src extra : Finset (Fin N),
      extra.card ≤ 10 → ∀ Z Z' : Config d N, (∀ k ∈ src, Z' k = Z k) →
      GoodEvent 1 e r₀ δ H M Zf t src Z → GoodEvent 2 e r₀ δ H M Zf t (src ∪ extra) Z' := by
  intro δ hδ0 hδ1
  have hd : 2 ≤ d := by omega
  have hα0 : 0 ≤ alpha d e := by linarith
  obtain ⟨C5, hC5, h5⟩ := Jmaj_div_clause hd hKreg hs0 hK hrange hw hf hZ e K₀
  set c : ℝ := max K₀ 0 / Real.log 2 with hcdef
  have hc0 : 0 ≤ c := div_nonneg (le_max_right _ _) (Real.log_nonneg one_le_two)
  obtain ⟨N₁, hN₁⟩ := eventually_log_mul_rpow_le (10 * C5) (ε := 3 * δ / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_log_mul_rpow_le (20 * (c + 1)) (ε := δ + κ) (by linarith)
  refine ⟨max N₁ N₂, fun N hN H M hR t ht src extra hcard Z Z' hZZ hgood => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := hR.1
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hMK : (N : ℝ) ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hMH : M ≤ H := hR.2.2.2.2.2.2.1
  have hδM : deltaL N δ H (alpha d e) M ≤ (N : ℝ) ^ (-κ) := hR.2.2.2.2.2.2.2.2.2.1
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hMK
  have hH0 : 0 < H := hM0.trans_le hMH
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hinv0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hJ0 : ∀ z z', 0 ≤ Jmaj N δ H (alpha d e) M r₀ Zf t z z' := fun z z' =>
    intervalIntegral.integral_nonneg (max_le (by linarith) ht.1) fun _ _ =>
      gMaj_nonneg hN0 hH0.le hM0 _ _
  have hF0 : ∀ z z', 0 ≤ Jfar H (alpha d e) r₀ Zf t z z' := fun z z' =>
    intervalIntegral.integral_nonneg (max_le (by linarith) ht.1) fun _ _ => gFar_nonneg _ _ _ _ _
  -- near part of one added source
  have hnear : ∀ z z', ((N : ℝ) - 1)⁻¹ * Jmaj N δ H (alpha d e) M r₀ Zf t z z' ≤
      C5 * (1 + Real.log N) * (N : ℝ) ^ (-δ) := fun z z' => by
    rw [mul_comm, ← div_eq_mul_inv]; exact h5 κ r₀ δ N H M hκ.le hR t ht z z'
  have hnear10 : 10 * (C5 * (1 + Real.log N) * (N : ℝ) ^ (-δ)) ≤ (N : ℝ) ^ (-(δ / 4)) := by
    have h := hN₁ N (le_of_max_le_left hN)
    have hs : (N : ℝ) ^ (-δ) = (N : ℝ) ^ (-(3 * δ / 4)) * (N : ℝ) ^ (-(δ / 4)) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [hs]
    have hq : 0 ≤ (N : ℝ) ^ (-(δ / 4)) := Real.rpow_nonneg hN0.le _
    calc 10 * (C5 * (1 + Real.log N) * ((N : ℝ) ^ (-(3 * δ / 4)) * (N : ℝ) ^ (-(δ / 4))))
        = (10 * C5 * (1 + Real.log N) * (N : ℝ) ^ (-(3 * δ / 4))) * (N : ℝ) ^ (-(δ / 4)) := by ring
      _ ≤ 1 * (N : ℝ) ^ (-(δ / 4)) := mul_le_mul_of_nonneg_right h hq
      _ = _ := one_mul _
  -- far part of one added source
  have hHM : H * H ^ (-alpha d e) ≤ (N : ℝ) ^ (-κ) * (N : ℝ) ^ (1 - δ) := by
    have h1 : H ^ (-alpha d e) ≤ M ^ (-alpha d e) := Real.rpow_le_rpow_of_nonpos hM0 hMH (by linarith)
    have h2 : H * M ^ (-alpha d e) = deltaL N δ H (alpha d e) M * (N : ℝ) ^ (1 - δ) := by
      unfold deltaL
      have : (N : ℝ) ^ (-1 + δ) * (N : ℝ) ^ (1 - δ) = 1 := by
        rw [← Real.rpow_add hN0]; ring_nf; exact Real.rpow_zero _
      calc H * M ^ (-alpha d e) = ((N : ℝ) ^ (-1 + δ) * (N : ℝ) ^ (1 - δ)) * (H * M ^ (-alpha d e)) := by
            rw [this, one_mul]
        _ = _ := by ring
    calc H * H ^ (-alpha d e) ≤ H * M ^ (-alpha d e) := mul_le_mul_of_nonneg_left h1 hH0.le
      _ = _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right hδM (Real.rpow_nonneg hN0.le _)
  have hNinv : ((N : ℝ) - 1)⁻¹ ≤ 2 * (N : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ (by linarith)]
    have : 2 * (N : ℝ)⁻¹ * ((N : ℝ) - 1) = 2 - 2 / N := by field_simp
    rw [this]
    have : 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact hN2
    linarith
  have hfar : ∀ z z', ((N : ℝ) - 1)⁻¹ * Jfar H (alpha d e) r₀ Zf t z z' ≤
      2 * ((c + 1) * (1 + Real.log N)) * (N : ℝ) ^ (-(δ + κ)) := fun z z' => by
    have hJ := Jfar_le hN1 hM0 hMK hMH hα0 Zf ht.1 z z' (r₀ := r₀)
    have hcl : c * Real.log N + 1 ≤ (c + 1) * (1 + Real.log N) := by nlinarith
    have hpow : (N : ℝ) ^ (-κ) * (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ (-1 : ℝ) = (N : ℝ) ^ (-(δ + κ)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
    have hB : 0 ≤ c * Real.log N + 1 := by positivity
    calc ((N : ℝ) - 1)⁻¹ * Jfar H (alpha d e) r₀ Zf t z z'
        ≤ (2 * (N : ℝ) ^ (-1 : ℝ)) * (H * ((c * Real.log N + 1) * H ^ (-alpha d e))) :=
          mul_le_mul hNinv hJ (hF0 z z') (by positivity)
      _ = 2 * (c * Real.log N + 1) * (H * H ^ (-alpha d e)) * (N : ℝ) ^ (-1 : ℝ) := by ring
      _ ≤ 2 * ((c + 1) * (1 + Real.log N)) * ((N : ℝ) ^ (-κ) * (N : ℝ) ^ (1 - δ)) *
            (N : ℝ) ^ (-1 : ℝ) := by
          gcongr
      _ = _ := by rw [mul_assoc _ _ ((N : ℝ) ^ (-1 : ℝ)), hpow]
  have hfar10 : 10 * (2 * ((c + 1) * (1 + Real.log N)) * (N : ℝ) ^ (-(δ + κ))) ≤ 1 := by
    have h := hN₂ N (le_of_max_le_right hN)
    linarith [show 10 * (2 * ((c + 1) * (1 + Real.log N)) * (N : ℝ) ^ (-(δ + κ))) =
      20 * (c + 1) * (1 + Real.log N) * (N : ℝ) ^ (-(δ + κ)) by ring]
  have hnb : 0 ≤ C5 * (1 + Real.log N) * (N : ℝ) ^ (-δ) := by
    have := Real.rpow_nonneg hN0.le (-δ); positivity
  have hfb : 0 ≤ 2 * ((c + 1) * (1 + Real.log N)) * (N : ℝ) ^ (-(δ + κ)) := by
    have := Real.rpow_nonneg hN0.le (-(δ + κ)); positivity
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have hA : ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, Jmaj N δ H (alpha d e) M r₀ Zf t z (Z' k) ≤
        1 * (N : ℝ) ^ (-(δ / 4)) := by
      rw [Finset.sum_congr rfl fun k hk => by rw [hZZ k hk]]; exact hgood.1 z
    have := union_ten_le src extra (fun k => Jmaj N δ H (alpha d e) M r₀ Zf t z (Z' k))
      (fun k => hJ0 _ _) hinv0 hA (fun k _ => hnear z (Z' k)) hcard hnb
    linarith
  · have hA : ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, Jfar H (alpha d e) r₀ Zf t z (Z' k) ≤ 1 := by
      rw [Finset.sum_congr rfl fun k hk => by rw [hZZ k hk]]; exact hgood.2 z
    have := union_ten_le src extra (fun k => Jfar H (alpha d e) r₀ Zf t z (Z' k))
      (fun k => hF0 _ _) hinv0 hA (fun k _ => hfar z (Z' k)) hcard hfb
    linarith

end KineticRiesz.Impl.LaneC.ShiftsAux
