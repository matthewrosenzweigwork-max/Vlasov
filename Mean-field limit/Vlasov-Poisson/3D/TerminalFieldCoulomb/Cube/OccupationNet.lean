import Mathlib

/-!
# Occupation after propagation: spatial net and exceptional-time estimates (supporting estimate `cube_occupation`, the corresponding source passage--the corresponding source passage)

Purely measure-theoretic ingredients of items (c), (d) of the source (the corresponding source passage--the corresponding source passage):

* `occ_exists_net`: a grid `δ`-net of the ball `B_R ⊂ ℝ³` with at most `(2⌈R/δ⌉+1)³` points
  (the corresponding source passage: "a spatial net of mesh `N^{-10}`").
* `occ_net_union_bound`: if `A ω` is `L`-Lipschitz, `L δ ≤ C₁`, and `P(A(y) > C₁) ≤ ε` for every net
  point `y`, then `P(∃ x ∈ B_R, A(x) > 2C₁) ≤ #net · ε` (the corresponding source passage--the corresponding source passage).
* `occ_exceptional_measure_le`: Fubini and Markov (the corresponding source passage--the corresponding source passage): if `P(bad_s) ≤ ε` for all
  `s ∈ [0,t]`, with `bad` jointly measurable, then `P(|{s ∈ [0,t] : bad_s}| > η) ≤ t ε / η`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Finset
open scoped ENNReal

/-- A grid `δ`-net of the closed ball of radius `R` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem occ_exists_net {R δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 3)),
      (F.card : ℝ) ≤ (2 * (⌈R / δ⌉₊ : ℝ) + 1) ^ 3 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R → ∃ y ∈ F, ‖x - y‖ ≤ δ := by
  set m : ℕ := ⌈R / δ⌉₊ with hm
  let k : (Fin 3 → Finset.Icc (-(m : ℤ)) m) → EuclideanSpace ℝ (Fin 3) :=
    fun c => WithLp.toLp 2 (fun i => δ * ((c i : ℤ) : ℝ))
  refine ⟨(Finset.univ : Finset (Fin 3 → Finset.Icc (-(m : ℤ)) m)).image k, ?_, ?_⟩
  · have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3 → Finset.Icc (-(m : ℤ)) m))) (f := k)
    have h2 : (Finset.univ : Finset (Fin 3 → Finset.Icc (-(m : ℤ)) m)).card = (2 * m + 1) ^ 3 := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp
      omega
    calc ((Finset.image k Finset.univ).card : ℝ) ≤ (((2 * m + 1) ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast h2 ▸ h1
      _ = _ := by push_cast; ring
  · intro x hx
    have hcoord : ∀ i, ∃ c : Finset.Icc (-(m : ℤ)) m, |x i - δ * ((c : ℤ) : ℝ)| ≤ δ / 2 := by
      intro i
      set n : ℤ := round (x i / δ) with hn
      have hr : |x i / δ - n| ≤ 1 / 2 := abs_sub_round _
      have hxi : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hx
      have hle : |x i / δ| ≤ m := by
        rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
        calc |x i| ≤ R := hxi
          _ = R / δ * δ := by field_simp
          _ ≤ m * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ.le
      have hn1 : |(n : ℝ)| ≤ m + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (n : ℝ) (x i / δ)
        rw [abs_sub_comm] at this
        linarith
      have hnm : |n| ≤ m := by
        have : |(n : ℝ)| < m + 1 := by linarith
        have h3 : |n| < m + 1 := by exact_mod_cast this
        omega
      refine ⟨⟨n, Finset.mem_Icc.2 (abs_le.1 hnm)⟩, ?_⟩
      · show |x i - δ * (n : ℝ)| ≤ δ / 2
        have : x i - δ * n = δ * (x i / δ - n) := by field_simp
        rw [this, abs_mul, abs_of_pos hδ]
        nlinarith
    choose c hc using hcoord
    refine ⟨k c, Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [EuclideanSpace.norm_eq]
    have hsq : ∀ i, ‖(x - k c) i‖ ^ 2 ≤ (δ / 2) ^ 2 := by
      intro i
      have : ‖(x - k c) i‖ = |x i - δ * ((c i : ℤ) : ℝ)| := by
        simp [k]
      rw [this]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    calc Real.sqrt (∑ i, ‖(x - k c) i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin 3, (δ / 2) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hsq i)
      _ ≤ δ := by
          rw [Real.sqrt_le_left hδ.le]
          simp
          nlinarith

/-- **Net and union bound** (the corresponding source passage--the corresponding source passage): a Lipschitz random function bounded by `C₁` on a `δ`-net with
`L δ ≤ C₁` is bounded by `2C₁` on the ball, except on an event of probability `≤ #net · ε`. -/
theorem occ_net_union_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : Ω → EuclideanSpace ℝ (Fin 3) → ℝ} {C1 L δ R ε : ℝ}
    (hLδ : L * δ ≤ C1)
    (hlip : ∀ ω x y, |A ω x - A ω y| ≤ L * ‖x - y‖) (F : Finset (EuclideanSpace ℝ (Fin 3)))
    (hF : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R → ∃ y ∈ F, ‖x - y‖ ≤ δ) (hL : 0 ≤ L)
    (hP : ∀ y ∈ F, P {ω | C1 < A ω y} ≤ ENNReal.ofReal ε) :
    P {ω | ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R ∧ 2 * C1 < A ω x} ≤
      (F.card : ℝ≥0∞) * ENNReal.ofReal ε := by
  have hsub : {ω | ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ R ∧ 2 * C1 < A ω x} ⊆
      ⋃ y ∈ F, {ω | C1 < A ω y} := by
    rintro ω ⟨x, hx, hlt⟩
    obtain ⟨y, hyF, hxy⟩ := hF x hx
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨y, hyF, ?_⟩
    have h1 := hlip ω x y
    have h2 : L * ‖x - y‖ ≤ L * δ := mul_le_mul_of_nonneg_left hxy hL
    have h3 := (abs_le.1 h1).2
    linarith
  calc _ ≤ P (⋃ y ∈ F, {ω | C1 < A ω y}) := measure_mono hsub
    _ ≤ ∑ y ∈ F, P {ω | C1 < A ω y} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ F, ENNReal.ofReal ε := Finset.sum_le_sum hP
    _ = _ := by simp

/-- **Exceptional times** (the corresponding source passage--the corresponding source passage, Fubini and Markov): if `P(bad_s) ≤ ε` for every `s ∈ [0,t]` and
`bad` is jointly measurable, then `η · P(|{s ∈ [0,t] : bad_s}| > η) ≤ t ε`. -/
theorem occ_exceptional_measure_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {bad : ℝ → Ω → Prop} (hm : MeasurableSet {p : ℝ × Ω | bad p.1 p.2}) {t : ℝ} (ht : 0 ≤ t)
    {ε : ℝ≥0∞} (hP : ∀ s ∈ Icc (0 : ℝ) t, P {ω | bad s ω} ≤ ε) (η : ℝ≥0∞) :
    η * P {ω | η < volume {s ∈ Icc (0 : ℝ) t | bad s ω}} ≤ ENNReal.ofReal t * ε := by
  set S : Set (ℝ × Ω) := {p | p.1 ∈ Icc (0 : ℝ) t ∧ bad p.1 p.2} with hS
  have hSm : MeasurableSet S := measurableSet_Icc.preimage measurable_fst |>.inter hm
  have hg : Measurable fun ω => volume {s ∈ Icc (0 : ℝ) t | bad s ω} := by
    exact (measurable_measure_prodMk_right hSm :
      Measurable fun ω => (volume : Measure ℝ) ((fun s => (s, ω)) ⁻¹' S))
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P) hg.aemeasurable η
  have h1 : ∫⁻ ω, volume {s ∈ Icc (0 : ℝ) t | bad s ω} ∂P ≤ ENNReal.ofReal t * ε := by
    have := Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := P) hSm
    have h2 : (volume.prod P) S = ∫⁻ ω, volume {s ∈ Icc (0 : ℝ) t | bad s ω} ∂P := by
      rw [Measure.prod_apply_symm hSm]; rfl
    rw [← h2, Measure.prod_apply hSm]
    calc ∫⁻ s, P (Prod.mk s ⁻¹' S) ∂volume
        ≤ ∫⁻ s, (Icc (0 : ℝ) t).indicator (fun _ => ε) s ∂volume := by
          refine lintegral_mono fun s => ?_
          by_cases hs : s ∈ Icc (0 : ℝ) t
          · rw [indicator_of_mem hs]
            refine le_trans (measure_mono ?_) (hP s hs)
            intro ω hω; exact hω.2
          · rw [indicator_of_notMem hs]
            have : Prod.mk s ⁻¹' S = ∅ := by
              ext ω
              simp only [hS, Set.mem_preimage, mem_empty_iff_false, iff_false]
              exact fun h => hs h.1
            simp [this]
      _ = ε * volume (Icc (0 : ℝ) t) := lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal t * ε := by
          rw [Real.volume_Icc, sub_zero, mul_comm]
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) (hmk.trans h1)
  intro ω hω
  exact (show η < _ from hω).le

end TerminalFieldCoulomb.Cube
