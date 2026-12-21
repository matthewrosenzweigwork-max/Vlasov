module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftCond

/-!
# Conditional shifted hits, velocity kind (eq:vel; sec:geometry l.2039-2045)

CONDITIONAL HELPER. This is not a node, and the provider must not use it until B's S2b/S3 are
proved and staged. The hypotheses `hS2b` and `hUD` are, verbatim, the conclusions of B's
`good_add_sources` and `shift_UD` (shifts interface v5, 837c8076…), so those theorems discharge them by
direct application.

On the good event for the sources other than `j`, S2b keeps the good event along the whole `z_j`-fiber.
eq:UD then makes `v_j ↦ ζ U_j^{ji}` a `1/2`-Lipschitz perturbation bounded by `C`. The
B-independent cores `hit_first_velShift` and `hit_weighted_velShift` then apply.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents

variable {d : ℕ}

theorem calm_nonneg' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {A : E → ℝ} (hA : ∀ x, 0 ≤ A x) {x₀ : E} {L : ℝ}
    (h : ∀ᶠ x in 𝓝 x₀, A x ≤ L * ‖x - x₀‖) : 0 ≤ L := by
  by_contra hL
  push_neg at hL
  obtain ⟨x, hx, hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {x₀}ᶜ) (a := x₀))).exists
  have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : L * ‖x - x₀‖ < 0 := mul_neg_of_neg_of_pos hL hpos
  linarith [hA x]

theorem indicator_closedBall_sub (c p : Pos d) (R : ℝ) :
    (closedBall (0 : Pos d) R).indicator (1 : Pos d → ℝ≥0∞) (c - p) =
      (closedBall c R).indicator 1 p := by
  have h : c - p ∈ closedBall (0 : Pos d) R ↔ p ∈ closedBall c R := by
    rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, sub_zero, norm_sub_rev]
  by_cases hp : p ∈ closedBall c R
  · rw [indicator_of_mem hp, indicator_of_mem (h.2 hp)]; rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun h' => hp (h.1 h'))]

/-- The positive lower end of the regime: `0 < H`. -/
theorem shiftRegime_H_pos {e κ K₀ r₀ δ N H M : ℝ} (h : ShiftRegime d e κ K₀ r₀ δ N H M) :
    0 < H := by
  obtain ⟨hN, -, -, -, -, hKM, hMH, -⟩ := h
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (hKM.trans hMH)

/-- **Conditional** velocity-shifted first-hit and weighted bounds, integrating the label `j`. -/
theorem hit_vel_cond (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (r₀ e κ K₀ : ℝ)
    (hS2b : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src extra : Finset (Fin N),
      extra.card ≤ 10 → ∀ Z Z' : Config d N, (∀ k ∈ src, Z' k = Z k) →
      GoodEvent 1 e r₀ δ H M Zf t src Z → GoodEvent 2 e r₀ δ H M Zf t (src ∪ extra) Z')
    (hUD : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N),
      ∀ a ≤ (2 : ℝ), ∀ Z : Config d N, GoodEvent a e r₀ δ H M Zf t src Z → ∀ i j : Fin N,
      ‖Ushift K χ r₀ M δ H (alpha d e) f Zf src Z i j t‖ ≤ C ∧
      ∃ Lx Lv : Fin N → ℝ,
        (∀ k, CalmX (fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf src Y i j t) Z k (Lx k)) ∧
        (∀ k, CalmV (fun Y => Ushift K χ r₀ M δ H (alpha d e) f Zf src Y i j t) Z k (Lv k)) ∧
        ∑ k, (H * Lx k + Lv k) ≤ C * (N : ℝ) ^ (-(δ / 4)))
    {α' : ℝ} (hα0 : 0 ≤ α') (hαd : α' < d) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (Z : Config d N) (i j : Fin N), i ≠ j →
      GoodEvent 1 e r₀ δ H M Zf t (Finset.univ.erase j) Z → ∀ ζ ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) T,
      (∀ r : ℝ, ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inl ζ))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal C * volume (closedBall (0 : Pos d) (2 * r))) ∧
      (u ≤ t → t - u ≤ τ₀ → ∀ (y' : Pos d) (r : ℝ), 0 < r → r ≤ 1 →
        ∫⁻ z, (closedBall (0 : Pos d) (2 * r)).indicator 1
          (hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inl ζ))
            (Function.update Z j z) i j t u) * ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α')) *
            ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α'))) := by
  intro δ hδ0 hδ1
  haveI : Nontrivial (Pos d) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨CU, hCU, NU, hNU⟩ := hUD δ hδ0 hδ1
  obtain ⟨NS, hNS⟩ := hS2b δ hδ0 hδ1
  obtain ⟨N1, hN1⟩ := eventually_small CU (1 / 2) δ (by norm_num) hδ0
  obtain ⟨C1, hC1, hfirst⟩ := hit_first_velShift hd hK2 hs hKb hr hw hsol hZ CU hCU.le
  obtain ⟨τ₀, hτ₀, C2, hC20, hweighted⟩ :=
    hit_weighted_velShift hd hK2 hs hKb hr hw hsol hZ hα0 hαd CU hCU.le
  refine ⟨τ₀, hτ₀, max C1.toReal C2, le_max_of_le_right hC20, max (max NU NS) N1,
    fun N hN H M hreg t ht Z i j hij hgood ζ hζ u hu => ?_⟩
  have hNU' : NU ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNS' : NS ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1' : N1 ≤ N := (le_max_right _ _).trans hN
  have hH : 0 < H := shiftRegime_H_pos hreg
  set Lst : ℝ := CU * (N : ℝ) ^ (-(δ / 4)) with hLst
  have hLst0 : 0 ≤ Lst := by positivity
  have hLsth : Lst ≤ 1 / 2 := hN1 N hN1'
  -- the good event along the whole fiber
  have hG : ∀ z : Phase d, GoodEvent 2 e r₀ δ H M Zf t Finset.univ (Function.update Z j z) := by
    intro z
    have h := hNS N hNS' H M hreg t ht (Finset.univ.erase j) {j} (by simp) Z
      (Function.update Z j z) (fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
      hgood
    have hu : Finset.univ.erase j ∪ {j} = Finset.univ := by
      ext k; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton,
        and_true]; tauto
    rwa [hu] at h
  set F : Phase d → Pos d := fun z =>
    Ushift K χ r₀ M δ H (alpha d e) f Zf Finset.univ (Function.update Z j z) j i t with hF
  have hFfacts : ∀ z : Phase d, ‖F z‖ ≤ CU ∧
      (∀ᶠ x in 𝓝 z.1, ‖F (x, z.2) - F z‖ ≤ Lst / H * ‖x - z.1‖) ∧
      (∀ᶠ v in 𝓝 z.2, ‖F (z.1, v) - F z‖ ≤ Lst * ‖v - z.2‖) := by
    intro z
    obtain ⟨hUb, Lx, Lv, hcx, hcv, hsum⟩ :=
      hNU N hNU' H M hreg t ht Finset.univ 2 le_rfl (Function.update Z j z) (hG z) j i
    have hYj : (Function.update Z j z) j = z := Function.update_self _ _ _
    have hcx' := hcx j
    have hcv' := hcv j
    unfold CalmX at hcx'
    unfold CalmV at hcv'
    rw [hYj] at hcx' hcv'
    simp_rw [updX_update] at hcx'
    simp_rw [updV_update] at hcv'
    have hLx0 : ∀ k, 0 ≤ Lx k := by
      intro k
      have := hcx k
      unfold CalmX at this
      exact calm_nonneg' (fun _ => norm_nonneg _) this
    have hLv0 : ∀ k, 0 ≤ Lv k := by
      intro k
      have := hcv k
      unfold CalmV at this
      exact calm_nonneg' (fun _ => norm_nonneg _) this
    have hterm : H * Lx j + Lv j ≤ Lst := by
      refine le_trans ?_ hsum
      exact Finset.single_le_sum (f := fun k => H * Lx k + Lv k)
        (fun k _ => add_nonneg (mul_nonneg hH.le (hLx0 k)) (hLv0 k)) (Finset.mem_univ j)
    have hLv : Lv j ≤ Lst := by nlinarith [mul_nonneg hH.le (hLx0 j)]
    have hLx : Lx j ≤ Lst / H := by
      rw [le_div_iff₀ hH]; nlinarith [hLv0 j]
    refine ⟨hUb, ?_, ?_⟩
    · filter_upwards [hcx'] with x hx
      exact hx.trans (mul_le_mul_of_nonneg_right hLx (norm_nonneg _))
    · filter_upwards [hcv'] with v hv
      exact hv.trans (mul_le_mul_of_nonneg_right hLv (norm_nonneg _))
  obtain ⟨hFv, -, hFc⟩ := fiber_lipschitz (F := F) (fun z => (hFfacts z).2.1)
    (fun z => (hFfacts z).2.2)
  set S : Phase d → Pos d := fun z => ζ • F z with hS
  have hSm : Measurable S := (hFc.const_smul ζ).measurable
  have hSl : ∀ x a b, ‖S (x, a) - S (x, b)‖ ≤ 1 / 2 * ‖a - b‖ := by
    intro x a b
    simp only [hS]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ.1]
    have h1 := hFv x a b
    have h2 : ζ * ‖F (x, a) - F (x, b)‖ ≤ 1 * (Lst * ‖a - b‖) :=
      mul_le_mul hζ.2 h1 (norm_nonneg _) zero_le_one
    nlinarith [norm_nonneg (a - b)]
  have hSb : ∀ z, ‖S z‖ ≤ CU := by
    intro z
    simp only [hS]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ.1]
    calc ζ * ‖F z‖ ≤ 1 * CU := mul_le_mul hζ.2 (hFfacts z).1 (norm_nonneg _) zero_le_one
      _ = CU := one_mul _
  -- the hit in terms of the fiber
  set c : Pos d := Xtilde K χ r₀ M δ H (alpha d e) f Zf Finset.univ Z i j ζ t u with hc
  have hhit : ∀ z : Phase d, hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ (Sum.inr (Sum.inl ζ))
      (Function.update Z j z) i j t u = c - (flowAt Zf u t (z.1, z.2 - S z)).1 := by
    intro z
    simp only [hitDiff, hc, Xtilde, hS, hF]
    rw [Function.update_of_ne hij, Function.update_self,
      Ushift_update_j K χ r₀ M δ H (alpha d e) f Zf Finset.univ Z hij z t]
  have hCle1 : C1 ≤ ENNReal.ofReal (max C1.toReal C2) := by
    calc C1 = ENNReal.ofReal C1.toReal := (ENNReal.ofReal_toReal hC1.ne).symm
      _ ≤ ENNReal.ofReal (max C1.toReal C2) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨fun r => ?_, fun hut hτ y' r hr0 hr1 => ?_⟩
  · simp_rw [hhit, indicator_closedBall_sub]
    exact (hfirst u hu t ht c r S hSm hSl hSb).trans (mul_le_mul' hCle1 le_rfl)
  · simp_rw [hhit, indicator_closedBall_sub]
    refine (hweighted u hu t ht hut hτ c y' r hr0 hr1 S hSm hSl hSb).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ r ^ d * (r + (t - u)) ^ (-α') := by
      have : 0 ≤ t - u := by linarith
      positivity
    have h := mul_le_mul_of_nonneg_right (le_max_right C1.toReal C2) this
    calc C2 * r ^ d * (r + (t - u)) ^ (-α') = C2 * (r ^ d * (r + (t - u)) ^ (-α')) := by ring
      _ ≤ max C1.toReal C2 * (r ^ d * (r + (t - u)) ^ (-α')) := h
      _ = _ := by ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
