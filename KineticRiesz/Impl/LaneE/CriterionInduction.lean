module

public import KineticRiesz.Impl.LaneE.CriterionIntervalSeq

/-!
# prop:criterion, #induction and #contig-tN (l.1046-1053)

Collision-free solutions can be restarted (`isCFSolution_shift`) and glued (`isCFSolution_glue`), because the
field is autonomous. `criterion_events` runs the induction over a partition of `[0,T]` into steps of length `1/A`:
for every time sequence `t_N ∈ [0,T]`, every Borel `A_N` with `P_{t_N}(A_N) → 0` and every `G_N` with
`∫_0^T E_t G_N → 0`, the `Q_N`-probability of "breakdown by `t_N`, arrival in `A_N` at `t_N`, or
`∫_0^{t_N} G_N ≥ ε`" tends to zero. At each partition point the event in the restarted variables is transferred
through the restriction to surviving trajectories (source: "use the law restricted to surviving trajectories as
the initial subprobability for the next interval"). Consumers: C1, C3 (contiguity), C6 and hN1 (CriterionConseq).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

theorem isCFSolution_shift {F : Config d N → Config d N} {T : ℝ} {Z : Config d N} {z : ℝ → Config d N}
    (hz : IsCFSolution F T Z z) {a : ℝ} (ha : 0 ≤ a) :
    IsCFSolution F (T - a) (z a) (fun t => z (a + t)) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) (T - a), a + t ∈ Icc (0 : ℝ) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨by simp only [add_zero], fun t ht => hz.2.1 _ (hmem t ht), fun t ht => ?_⟩
  have h1 := (hz.2.2 _ (hmem t ht)).scomp t
    ((hasDerivWithinAt_id t (Icc (0 : ℝ) (T - a))).const_add a) (fun u hu => hmem u hu)
  rw [one_smul] at h1
  exact h1

theorem isCFSolution_glue {F : Config d N → Config d N} {a h : ℝ} {Z : Config d N}
    {z₁ z₂ : ℝ → Config d N} (h₁ : IsCFSolution F a Z z₁) (h₂ : IsCFSolution F h (z₁ a) z₂)
    (ha : 0 ≤ a) (hh : 0 ≤ h) :
    IsCFSolution F (a + h) Z (fun t => if t ≤ a then z₁ t else z₂ (t - a)) := by
  set g : ℝ → Config d N := fun t => if t ≤ a then z₁ t else z₂ (t - a) with hg
  have hg1 : ∀ t, t ≤ a → g t = z₁ t := fun t ht => by simp [hg, ht]
  have hg2 : ∀ t, a ≤ t → g t = z₂ (t - a) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · subst h; simp only [hg, le_refl, ite_true, sub_self]; exact h₂.1.symm
    · simp [hg, not_le.2 h]
  refine ⟨by rw [hg1 0 ha]; exact h₁.1, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total t a with hta | hta
    · rw [hg1 t hta]; exact h₁.2.1 t ⟨ht.1, hta⟩
    · rw [hg2 t hta]; exact h₂.2.1 (t - a) ⟨sub_nonneg.2 hta, by linarith [ht.2]⟩
  · rw [← Icc_union_Icc_eq_Icc ha (le_add_of_nonneg_right hh)]
    refine HasDerivWithinAt.union ?_ ?_
    · by_cases hta : t ≤ a
      · have h1 := h₁.2.2 t ⟨ht.1, hta⟩
        rw [hg1 t hta]
        exact h1.congr (fun u hu => hg1 u hu.2) (hg1 t hta)
      · have hnot : t ∉ closure (Icc (0 : ℝ) a) := by
          rw [closure_Icc]; exact fun h => hta h.2
        exact HasFDerivWithinAt.of_notMem_closure hnot
    · by_cases hat : a ≤ t
      · have h1 := (h₂.2.2 (t - a) ⟨sub_nonneg.2 hat, by linarith [ht.2]⟩).scomp t
          ((hasDerivWithinAt_id t (Icc a (a + h))).sub_const a)
          (show MapsTo (fun u => id u - a) (Icc a (a + h)) (Icc 0 h) from
            fun u hu => ⟨sub_nonneg.2 hu.1, by simp only [id]; linarith [hu.2]⟩)
        rw [one_smul] at h1
        rw [hg2 t hat]
        exact h1.congr (fun u hu => hg2 u hu.1) (hg2 t hat)
      · have hnot : t ∉ closure (Icc a (a + h)) := by
          rw [closure_Icc]; exact fun h => hat h.1
        exact HasFDerivWithinAt.of_notMem_closure hnot

/-- **#induction** (l.1046-1053): for every probability (or sub-probability) sequence `Q_N` contiguous to `P_0`,
every time sequence `t_N ∈ [0,T]`, every Borel `A_N` with `P_{t_N}(A_N) → 0` and every Borel `G_N` with
`∫_0^T E_t G_N → 0`, the `Q_N`-probability of breakdown by `t_N`, arrival in `A_N` at `t_N`, or
`∫_0^{t_N} G_N ≥ ε` tends to zero. -/
theorem criterion_events (hd : 2 ≤ d) {K : Pos d → Pos d} {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) (c : ℕ → ℝ) {A B : ℝ}
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hstats : ∀ m : ℕ, 1 ≤ m → ∃ Qm : (N : ℕ) → ℝ → Config d N → ℝ,
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
      (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
        Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
          ENNReal.ofReal (|logDerivAlong (pairField (c N) K) (Qm N) t Z| - A * m)
            ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))))
    (Q : (N : ℕ) → Measure (Config d N)) (hQ : ContiguousTo Q (prodLaw f₀))
    (tN : ℕ → ℝ) (htN : ∀ N, tN N ∈ Icc (0 : ℝ) T) (An : (N : ℕ) → Set (Config d N))
    (hAn : ∀ N, MeasurableSet (An N))
    (hAn0 : Tendsto (fun N => prodLaw (f (tN N)) N (An N)) atTop (𝓝 0))
    (G : (N : ℕ) → ℝ × Config d N → ℝ) (hG : ∀ N, Measurable (G N))
    (hG0 : Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z))
      ∂(prodLaw (f t) N)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεt : ε ≠ ∞) :
    Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (c N) K) (tN N) Z ∨
      ∃ z, IsCFSolution (pairField (c N) K) (tN N) Z z ∧ (z (tN N) ∈ An N ∨
        ε ≤ ∫⁻ t in Icc (0 : ℝ) (tN N), ENNReal.ofReal (G N (t, z t)))}) atTop (𝓝 0) := by
  classical
  have hf0 : f 0 = f₀ := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.f_zero_eq hf₀ hsol hT
  have hApos : 0 < A := zero_lt_one.trans_le hA1
  set δ : ℝ := 1 / A with hδ
  have hδpos : 0 < δ := by positivity
  have hAδ : A * δ = 1 := by rw [hδ]; field_simp
  -- the induction statement at a partition point `a`
  let P : ℝ → Prop := fun a => ∀ tN : ℕ → ℝ, (∀ N, tN N ∈ Icc (0 : ℝ) a) →
    ∀ An : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (An N)) →
    Tendsto (fun N => prodLaw (f (tN N)) N (An N)) atTop (𝓝 0) →
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ →
    Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (c N) K) (tN N) Z ∨
      ∃ z, IsCFSolution (pairField (c N) K) (tN N) Z z ∧ (z (tN N) ∈ An N ∨
        ε ≤ ∫⁻ t in Icc (0 : ℝ) (tN N), ENNReal.ofReal (G N (t, z t)))}) atTop (𝓝 0)
  have hbase : P 0 := by
    intro tN htN An hAn hAn0 ε hε0 hεt
    have htN0 : ∀ N, tN N = 0 := fun N => le_antisymm (htN N).2 (htN N).1
    have key : Tendsto (fun N => prodLaw (f 0) N {W | ¬ SurvivesOn (pairField (c N) K) (tN N) W ∨
        ∃ z, IsCFSolution (pairField (c N) K) (tN N) W z ∧ (z (tN N) ∈ An N ∨
          ε ≤ ∫⁻ t in Icc (0 : ℝ) (tN N), ENNReal.ofReal (G N (t, z t)))}) atTop (𝓝 0) := by
      have := interval_tendsto hd hK2 hKb hs hw hf₀ hsol c hA1 hB1 hstats (a := 0) (h := 0)
        le_rfl (by linarith) (by simp) tN (fun N => by rw [htN0 N]; exact ⟨le_rfl, le_rfl⟩) An hAn
        (by simpa only [zero_add] using hAn0) G hG hG0 hε0 hεt
      simpa only [zero_add] using this
    rw [hf0] at key
    have hQE := hQ (fun N => toMeasurable (prodLaw f₀ N) _) (fun N => measurableSet_toMeasurable _ _)
      (by simpa only [measure_toMeasurable] using key)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQE (fun N => zero_le)
      (fun N => measure_mono (subset_toMeasurable _ _))
  have hstep : ∀ a, 0 ≤ a → a ≤ T → P a → P (min (a + δ) T) := by
    intro a ha haT hPa tN htN An hAn hAn0 ε hε0 hεt
    set h : ℝ := min (a + δ) T - a with hh_def
    have hh0 : 0 ≤ h := by rw [hh_def]; exact sub_nonneg.2 (le_min (by linarith) haT)
    have hhδ : h ≤ δ := by rw [hh_def]; linarith [min_le_left (a + δ) T]
    have hAh : A * h ≤ 1 := hAδ ▸ mul_le_mul_of_nonneg_left hhδ hApos.le
    have hahT : a + h ≤ T := by rw [hh_def]; linarith [min_le_right (a + δ) T]
    have htNa' : ∀ N, tN N ≤ a + h := fun N => by rw [hh_def]; linarith [(htN N).2]
    set hN : ℕ → ℝ := fun N => max (tN N - a) 0 with hhN_def
    have hhN : ∀ N, hN N ∈ Icc (0 : ℝ) h := fun N =>
      ⟨le_max_right _ _, max_le (by linarith [htNa' N]) hh0⟩
    have hhNeq : ∀ N, a < tN N → a + hN N = tN N := fun N hN' => by
      simp only [hhN_def, max_eq_left (sub_nonneg.2 hN'.le)]; ring
    set A2 : (N : ℕ) → Set (Config d N) := fun N => if a < tN N then An N else ∅ with hA2_def
    set A1 : (N : ℕ) → Set (Config d N) := fun N => if a < tN N then ∅ else An N with hA1_def
    set t1 : ℕ → ℝ := fun N => min (tN N) a with ht1_def
    have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε0, ENNReal.ofNat_ne_top⟩
    have hε2t : ε / 2 ≠ ∞ := ENNReal.div_ne_top hεt two_ne_zero
    have hA2m : ∀ N, MeasurableSet (A2 N) := fun N => by
      simp only [hA2_def]; split_ifs; exacts [hAn N, MeasurableSet.empty]
    have hA1m : ∀ N, MeasurableSet (A1 N) := fun N => by
      simp only [hA1_def]; split_ifs; exacts [MeasurableSet.empty, hAn N]
    have hA20 : Tendsto (fun N => prodLaw (f (a + hN N)) N (A2 N)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAn0 (fun N => zero_le)
        (fun N => ?_)
      simp only [hA2_def]
      split_ifs with hta
      · rw [hhNeq N hta]
      · rw [measure_empty]; exact zero_le
    have hA10 : Tendsto (fun N => prodLaw (f (t1 N)) N (A1 N)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAn0 (fun N => zero_le)
        (fun N => ?_)
      simp only [hA1_def, ht1_def]
      split_ifs with hta
      · rw [measure_empty]; exact zero_le
      · rw [min_eq_left (not_lt.1 hta)]
    have hint := interval_tendsto hd hK2 hKb hs hw hf₀ hsol c hA1 hB1 hstats ha hahT hAh hN hhN A2
      hA2m hA20 G hG hG0 hε2 hε2t
    have hB1 := hPa t1 (fun N => ⟨le_min (htN N).1 ha, min_le_right _ _⟩) A1 hA1m hA10 (ε / 2)
      hε2 hε2t
    have hB2 := hPa (fun _ => a) (fun N => ⟨ha, le_rfl⟩)
      (fun N => toMeasurable (prodLaw (f a) N) _) (fun N => measurableSet_toMeasurable _ _)
      (by simpa only [measure_toMeasurable] using hint) (ε / 2) hε2 hε2t
    have hsum := hB1.add hB2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
      (fun N => (measure_mono ?_).trans (measure_union_le _ _))
    intro Z hZ
    by_cases hta : a < tN N
    · right
      have hA2N : A2 N = An N := by simp [hA2_def, hta]
      have htNeq : tN N = a + hN N := (hhNeq N hta).symm
      rcases hZ with hns | ⟨z, hz, hbad⟩
      · by_cases hsa : SurvivesOn (pairField (c N) K) a Z
        · obtain ⟨z₁, hz₁⟩ := hsa
          refine Or.inr ⟨z₁, hz₁, Or.inl (subset_toMeasurable _ _ (Or.inl ?_))⟩
          rintro ⟨z₂, hz₂⟩
          apply hns
          rw [htNeq]
          exact ⟨_, isCFSolution_glue hz₁ hz₂ ha (hhN N).1⟩
        · exact Or.inl hsa
      · have hz₁ := isCFSolution_mono hta.le hz
        have hz₂ : IsCFSolution (pairField (c N) K) (hN N) (z a) (fun t => z (a + t)) := by
          have := isCFSolution_shift hz ha
          rwa [show tN N - a = hN N by rw [htNeq]; ring] at this
        rcases hbad with hA' | hG'
        · refine Or.inr ⟨z, hz₁, Or.inl (subset_toMeasurable _ _ (Or.inr ⟨_, hz₂, Or.inl ?_⟩))⟩
          show z (a + hN N) ∈ A2 N
          rw [hA2N, ← htNeq]; exact hA'
        · set φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (G N (t, z t)) with hφ
          have hsplit : ∫⁻ t in Icc (0 : ℝ) (tN N), φ t ≤
              (∫⁻ t in Icc (0 : ℝ) a, φ t) + ∫⁻ t in Icc (0 : ℝ) (hN N), φ (a + t) := by
            rw [setLIntegral_Icc_shift φ a (hN N), ← htNeq, ← Icc_union_Icc_eq_Icc ha hta.le]
            exact lintegral_union_le _ _ _
          by_cases h1 : ε / 2 ≤ ∫⁻ t in Icc (0 : ℝ) a, φ t
          · exact Or.inr ⟨z, hz₁, Or.inr h1⟩
          · have h2 : ε / 2 ≤ ∫⁻ t in Icc (0 : ℝ) (hN N), φ (a + t) := by
              by_contra h2
              push Not at h1 h2
              have := (hG'.trans hsplit).trans_lt (ENNReal.add_lt_add h1 h2)
              rw [ENNReal.add_halves] at this
              exact lt_irrefl _ this
            exact Or.inr ⟨z, hz₁, Or.inl (subset_toMeasurable _ _ (Or.inr ⟨_, hz₂, Or.inr h2⟩))⟩
    · left
      have ht1 : t1 N = tN N := by simp only [ht1_def, min_eq_left (not_lt.1 hta)]
      have hA1N : A1 N = An N := by simp [hA1_def, hta]
      show ¬ SurvivesOn (pairField (c N) K) (t1 N) Z ∨
        ∃ z, IsCFSolution (pairField (c N) K) (t1 N) Z z ∧ (z (t1 N) ∈ A1 N ∨
          ε / 2 ≤ ∫⁻ t in Icc (0 : ℝ) (t1 N), ENNReal.ofReal (G N (t, z t)))
      rw [ht1, hA1N]
      rcases hZ with hns | ⟨z, hz, hbad⟩
      · exact Or.inl hns
      · refine Or.inr ⟨z, hz, ?_⟩
        rcases hbad with hA' | hG'
        · exact Or.inl hA'
        · exact Or.inr (ENNReal.half_le_self.trans hG')
  -- run the induction along `min (k δ) T`
  have hall : ∀ k : ℕ, P (min (k * δ) T) := by
    intro k
    induction k with
    | zero => simpa [min_eq_left hT] using hbase
    | succ k ih =>
      have heq : min (((k + 1 : ℕ) : ℝ) * δ) T = min (min ((k : ℝ) * δ) T + δ) T := by
        push_cast
        rcases le_total ((k : ℝ) * δ) T with hk | hk
        · rw [min_eq_left hk]; ring_nf
        · rw [min_eq_right hk, min_eq_right (by nlinarith), min_eq_right (by linarith)]
      rw [heq]
      exact hstep _ (le_min (by positivity) hT) (min_le_right _ _) ih
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  have hkT : T ≤ (k : ℝ) * δ := by rwa [div_le_iff₀ hδpos] at hk
  have hPT : P T := by simpa [min_eq_right hkT] using hall k
  exact hPT tN htN An hAn hAn0 ε hε0 hεt

end KineticRiesz.Impl.LaneE.Criterion
