module

public import KineticRiesz.Impl.LaneE.CriterionStop
public import KineticRiesz.Impl.LaneE.CriterionStopReal
public import KineticRiesz.Impl.LaneE.CriterionNull

/-!
# prop:criterion, one interval (l.995-1040): the event bound for a fixed `N` and `m`

Start at time `0` (time-shifted data) with density `ρ 0`, comparison function `Q` with
`e^{-m} ρ_t ≤ Q_t ≤ e^m ρ_t` on `[0,H]`, and truncated flows `Y n = X^{n+1}`. For `b ∈ [0,H]` with `α b ≤ m`,
the `ρ_0`-measure of the event "breakdown by `b`, arrival in `A` at `b`, or `∫_0^b G ≥ ε`" is at most
`e^{3m+1} (∫_0^b E_s ρ_s + ∫_A ρ_b + ε⁻¹ ∫_0^b G ρ_s)`, where `E = (|D log Q| - α)_+` along the true field
(`interval_bound`). The bounded-breakdown part is Lebesgue-null (CriterionNull, `d ≥ 2`). Consumer: #induction.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_config isAddHaarMeasure_volume_rconfig

/-- eq:pathratio in real form: `ρ_0 ≤ e^{3m+1} ρ_t` once `Q_t ≥ e^{-(αb+1)} Q_0` and `αb ≤ m`. -/
theorem ratio_le {m α b ρ0 ρt Q0 Qt : ℝ} (hαb : α * b ≤ m)
    (h0 : Real.exp (-m) * ρ0 ≤ Q0) (ht : Qt ≤ Real.exp m * ρt)
    (hθQ : Real.exp (-(α * b + 1)) * Q0 ≤ Qt) (hρt : 0 ≤ ρt) :
    ρ0 ≤ Real.exp (3 * m + 1) * ρt := by
  have e1 : ρ0 ≤ Real.exp m * Q0 := by
    have := mul_le_mul_of_nonneg_left h0 (Real.exp_pos m).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have e2 : Q0 ≤ Real.exp (α * b + 1) * Qt := by
    have := mul_le_mul_of_nonneg_left hθQ (Real.exp_pos (α * b + 1)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  calc ρ0 ≤ Real.exp m * Q0 := e1
    _ ≤ Real.exp m * (Real.exp (α * b + 1) * (Real.exp m * ρt)) := by
        gcongr; exact e2.trans (by gcongr)
    _ = Real.exp (m + (α * b + 1) + m) * ρt := by
        rw [Real.exp_add (m + (α * b + 1)) m, Real.exp_add m (α * b + 1)]; ring
    _ ≤ Real.exp (3 * m + 1) * ρt :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hρt

theorem continuous_projQ {H : ℝ} (hH : 0 ≤ H) {Q : ℝ → Config d N → ℝ}
    (hQL : LocallyLipschitzOn (Icc 0 H ×ˢ univ) (fun p : ℝ × Config d N => Q p.1 p.2)) :
    Continuous fun p : ℝ × Config d N => Q (projIcc 0 H hH p.1) p.2 := by
  have hm : Continuous fun p : ℝ × Config d N => (((projIcc 0 H hH p.1 : Icc (0 : ℝ) H) : ℝ), p.2) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  exact hQL.continuousOn.comp_continuous hm fun p => ⟨(projIcc 0 H hH p.1).2, mem_univ _⟩

/-- `E = (|D log Q| - α)_+` along the true field, with `Q` frozen outside `[0,H]` in the denominator (which makes
it jointly measurable; on `[0,H]` it is the frozen `logDerivAlong`). -/
noncomputable def excessE (c : ℝ) (K : Pos d → Pos d) {H : ℝ} (hH : 0 ≤ H) (Q : ℝ → Config d N → ℝ)
    (α : ℝ) (p : ℝ × Config d N) : ℝ≥0∞ :=
  ENNReal.ofReal (|fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) p (1, pairField c K p.2) /
    Q (projIcc 0 H hH p.1) p.2| - α)

theorem measurable_excessE (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {H : ℝ}
    (hH : 0 ≤ H) {Q : ℝ → Config d N → ℝ}
    (hQL : LocallyLipschitzOn (Icc 0 H ×ˢ univ) (fun p : ℝ × Config d N => Q p.1 p.2)) (α : ℝ) :
    Measurable (excessE c K hH Q α) :=
  ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
    ((measurable_fderiv_apply_field _ (measurable_pairField c hK2)).div
      (continuous_projQ hH hQL).measurable)).sub_const α)

theorem excessE_eq (c : ℝ) (K : Pos d → Pos d) {H : ℝ} (hH : 0 ≤ H) (Q : ℝ → Config d N → ℝ)
    (α : ℝ) {t : ℝ} (ht : t ∈ Icc 0 H) (Z : Config d N) :
    excessE c K hH Q α (t, Z) = ENNReal.ofReal (|logDerivAlong (pairField c K) Q t Z| - α) := by
  rw [logDerivAlong_eq_div]
  simp only [excessE, projIcc_of_mem hH ht]

/-- The drop step: a drop of `u = Q(·, Y · W)` below `θ Q(0,W)` before the exit from separation forces
the stopped integral of `E` to reach one. -/
theorem one_le_of_drop (c : ℝ) {K : Pos d → Pos d} {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {H : ℝ} (hH : 0 ≤ H) (n : ℕ)
    (Y : ℝ → Config d N → Config d N) (hYc : Continuous fun p : ℝ × Config d N => Y p.1 p.2)
    (W : Config d N) (hY0 : Y 0 W = W)
    (hYd : ∀ t ∈ Icc (0 : ℝ) H, HasDerivWithinAt (fun u => Y u W)
      (pairField c (truncK ((n : ℝ) + 1) K) (Y t W)) (Icc 0 H) t)
    (Q : ℝ → Config d N → ℝ) (hQL : LocallyLipschitzOn (Icc 0 H ×ˢ univ)
      (fun p : ℝ × Config d N => Q p.1 p.2))
    {α b : ℝ} (hα : 0 ≤ α) (hb : b ∈ Icc (0 : ℝ) H) (hQ0 : 0 < Q 0 W)
    (hgood : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 H → HasDerivAt (fun u => Q u (Y u W))
      (fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) (t, Y t W)
        (1, pairField c (truncK ((n : ℝ) + 1) K) (Y t W))) t)
    (hdrop : ∃ t ∈ Icc (0 : ℝ) b, (∀ u ∈ Ico (0 : ℝ) t, IsSep ((n : ℝ) + 1) (Y u W)) ∧
      Q t (Y t W) < Real.exp (-(α * b + 1)) * Q 0 W) :
    1 ≤ ∫⁻ t in Icc (0 : ℝ) b, (stopSet (fun t Z => Q (projIcc 0 H hH t) Z) Y ((n : ℝ) + 1)
      (Real.exp (-(α * b + 1)))).indicator
        (fun p => excessE c K hH Q α (p.1, Y p.1 p.2)) (t, W) := by
  obtain ⟨t, ht, hsep, hlt⟩ := hdrop
  set u : ℝ → ℝ := fun v => Q v (Y v W) with hu_def
  have hu0 : u 0 = Q 0 W := by simp only [hu_def, hY0]
  set θ := Real.exp (-(α * b + 1)) with hθ_def
  have hθ1 : θ < 1 := Real.exp_lt_one_iff.2 (by nlinarith [hb.1])
  have hRn : (0 : ℝ) < (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hYc1 : Continuous fun v => Y v W := hYc.comp (continuous_id.prodMk continuous_const)
  have hucont : ContinuousOn u (Icc 0 H) :=
    hQL.continuousOn.comp (continuousOn_id.prodMk hYc1.continuousOn) fun v hv => ⟨hv, mem_univ _⟩
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · exfalso
      rw [← h, hY0] at hlt
      have := mul_lt_of_lt_one_left hQ0 hθ1
      linarith
    · exact h
  have htH : t ≤ H := ht.2.trans hb.2
  have hcw : ContinuousWithinAt u (Icc 0 t) t :=
    (hucont t ⟨ht.1, htH⟩).mono (Icc_subset_Icc_right htH)
  have hev : ∀ᶠ x in 𝓝[Icc 0 t] t, u x < θ * Q 0 W := hcw.eventually (eventually_lt_nhds hlt)
  have := right_nhdsWithin_Ioo_neBot ht0
  obtain ⟨t', ht'lt, ht'mem⟩ :=
    ((hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and self_mem_nhdsWithin).exists
  have ht'H : t' ≤ H := ht'mem.2.le.trans htH
  have ht'b : t' ≤ b := ht'mem.2.le.trans ht.2
  have hsep' : ∀ v ∈ Icc (0 : ℝ) t', IsSep ((n : ℝ) + 1) (Y v W) := fun v hv =>
    hsep v ⟨hv.1, hv.2.trans_lt ht'mem.2⟩
  obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs hR1
  obtain ⟨LG, hLG⟩ := pairField_truncK_lipschitz (N := N) c hL₀
  obtain ⟨Lu, hLu⟩ := lipschitzOnWith_comp_flow hQL le_rfl ht'H hLG.continuous
    (y := fun v => Y v W) fun v hv => (hYd v ⟨hv.1, hv.2.trans ht'H⟩).mono (Icc_subset_Icc_right ht'H)
  set e : ℝ → ℝ≥0∞ := fun v => excessE c K hH Q α (v, Y v W) with he_def
  have he : Measurable e :=
    (measurable_excessE c hK2 hH hQL α).comp (measurable_id.prodMk hYc1.measurable)
  have hexp : θ ≤ Real.exp (-(α * (t' - 0) + 1)) := by
    rw [hθ_def]; exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left ht'b hα])
  have key := one_le_lintegral_of_drop (u := u) (e := e) (a := 0) (b := t') (α := α)
    ht'mem.1.le hα hLu he ?_ (by rw [hu0]; exact hQ0) ⟨t', right_mem_Icc.2 ht'mem.1.le, ?_⟩
  · refine key.trans ((setLIntegral_mono' measurableSet_Icc fun v hv => ?_).trans
      (lintegral_mono_set (Icc_subset_Icc_right ht'b)))
    by_cases hvd : v ∈ {s | ∀ s' ∈ Icc 0 s, u 0 * Real.exp (-(α * (t' - 0) + 1)) ≤ u s'}
    · rw [indicator_of_mem hvd]
      have hmem : (v, W) ∈ stopSet (fun t Z => Q (projIcc 0 H hH t) Z) Y ((n : ℝ) + 1) θ := by
        rw [mem_stopSet_iff]
        refine ⟨hv.1, fun v' hv' => ⟨?_, hsep' v' ⟨hv'.1, hv'.2.trans hv.2⟩⟩⟩
        have h0 : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
        have hv'H : v' ∈ Icc 0 H := ⟨hv'.1, hv'.2.trans (hv.2.trans ht'H)⟩
        simp only [projIcc_of_mem hH h0, projIcc_of_mem hH hv'H]
        have h1 := hvd v' hv'
        rw [hu0] at h1
        calc θ * Q 0 W = Q 0 W * θ := mul_comm _ _
          _ ≤ Q 0 W * Real.exp (-(α * (t' - 0) + 1)) := mul_le_mul_of_nonneg_left hexp hQ0.le
          _ ≤ u v' := h1
      rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hvd]; exact zero_le
  · filter_upwards [hgood] with v hv hvI _
    have hvH : v ∈ Ioo 0 H := ⟨hvI.1, hvI.2.trans_le ht'H⟩
    refine ⟨_, hv hvH, ?_⟩
    have hsv : IsSep ((n : ℝ) + 1) (Y v W) := hsep' v ⟨hvI.1.le, hvI.2.le⟩
    rw [pairField_truncK_eq hRn c K hsv]
    simp only [he_def, excessE, projIcc_of_mem hH ⟨hvH.1.le, hvH.2.le⟩]
    refine ENNReal.ofReal_le_ofReal ?_
    have := neg_le_abs (fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) (v, Y v W)
      (1, pairField c K (Y v W)) / Q v (Y v W))
    linarith
  · calc u t' < θ * Q 0 W := ht'lt
      _ = u 0 * θ := by rw [hu0, mul_comm]
      _ ≤ u 0 * Real.exp (-(α * (t' - 0) + 1)) := by
          rw [hu0]; exact mul_le_mul_of_nonneg_left hexp hQ0.le

/-- **One interval** (fixed `N`, `m`): the `ρ_0`-measure of "breakdown by `b`, arrival in `A` at time `b`,
or `∫_0^b G ≥ ε`" is at most `e^{3m+1}(∫_0^b ∫ E_t ρ_t + ∫_A ρ_b + ε⁻¹ ∫_0^b ∫ G ρ_t)` (l.995-1040). -/
theorem interval_bound (hd : 2 ≤ d) (c : ℝ) {K : Pos d → Pos d} {s CK : ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {H : ℝ} (hH : 0 ≤ H)
    (Y : ℕ → ℝ → Config d N → Config d N) (hY0 : ∀ n W, Y n 0 W = W)
    (hYd : ∀ n W, ∀ t ∈ Icc (0 : ℝ) H, HasDerivWithinAt (fun u => Y n u W)
      (pairField c (truncK ((n : ℝ) + 1) K) (Y n t W)) (Icc 0 H) t)
    (hYmp : ∀ n, ∀ t ∈ Icc (0 : ℝ) H, MeasurePreserving (Y n t) volume volume)
    (hYc : ∀ n, Continuous fun p : ℝ × Config d N => Y n p.1 p.2)
    (Q : ℝ → Config d N → ℝ)
    (hQL : LocallyLipschitzOn (Icc 0 H ×ˢ univ) (fun p : ℝ × Config d N => Q p.1 p.2))
    (ρ : ℝ → Config d N → ℝ) (hρm : ∀ t ∈ Icc (0 : ℝ) H, Measurable (ρ t))
    (hρ0 : ∀ t ∈ Icc (0 : ℝ) H, ∀ Z, 0 ≤ ρ t Z) {m α b : ℝ}
    (hQρ : ∀ t ∈ Icc (0 : ℝ) H, ∀ Z, Real.exp (-m) * ρ t Z ≤ Q t Z ∧ Q t Z ≤ Real.exp m * ρ t Z)
    (hdecay : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) H, ∀ Z, η ≤ ρ t Z → ‖Z‖ ≤ M)
    (hα : 0 ≤ α) (hb : b ∈ Icc (0 : ℝ) H) (hαb : α * b ≤ m)
    (A : Set (Config d N)) (hA : MeasurableSet A) (G : ℝ × Config d N → ℝ) (hG : Measurable G)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεt : ε ≠ ∞) :
    (volume.withDensity fun Z => ENNReal.ofReal (ρ 0 Z))
      {W | ¬ SurvivesOn (pairField c K) b W ∨ ∃ z, IsCFSolution (pairField c K) b W z ∧
        (z b ∈ A ∨ ε ≤ ∫⁻ t in Icc (0 : ℝ) b, ENNReal.ofReal (G (t, z t)))} ≤
      ENNReal.ofReal (Real.exp (3 * m + 1)) *
        ((∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z, ENNReal.ofReal (|logDerivAlong (pairField c K) Q t Z| - α) *
            ENNReal.ofReal (ρ t Z)) +
          (∫⁻ Z in A, ENNReal.ofReal (ρ b Z)) +
          ε⁻¹ * ∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z, ENNReal.ofReal (G (t, Z)) * ENNReal.ofReal (ρ t Z)) := by
  classical
  have h0H : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
  have hbH : Icc (0 : ℝ) b ⊆ Icc 0 H := Icc_subset_Icc_right hb.2
  set C := ENNReal.ofReal (Real.exp (3 * m + 1)) with hC
  have hCt : C ≠ ∞ := ENNReal.ofReal_ne_top
  set Qh : ℝ → Config d N → ℝ := fun t Z => Q (projIcc 0 H hH t) Z with hQh
  have hQhc : Continuous fun p : ℝ × Config d N => Qh p.1 p.2 := continuous_projQ hH hQL
  have hQheq : ∀ t ∈ Icc (0 : ℝ) H, ∀ Z, Qh t Z = Q t Z := fun t ht Z => by
    simp only [hQh, projIcc_of_mem hH ht]
  set θ := Real.exp (-(α * b + 1)) with hθ
  set S : ℕ → Set (ℝ × Config d N) := fun n => stopSet Qh (Y n) ((n : ℝ) + 1) θ with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => (isClosed_stopSet _ _ hQhc (hYc n)).measurableSet
  have hρ0m : Measurable (ρ 0) := hρm 0 h0H
  have hYm : ∀ n, Measurable fun p : ℝ × Config d N => Y n p.1 p.2 := fun n => (hYc n).measurable
  have hRpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  have hR1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  -- eq:survivor, pointwise
  have hsurv : ∀ n, ∀ t ∈ Icc (0 : ℝ) b, ∀ W, (t, W) ∈ S n →
      ENNReal.ofReal (ρ 0 W) ≤ C * ENNReal.ofReal (ρ t (Y n t W)) := by
    intro n t ht W hmem
    have h1 := ((mem_stopSet_iff.1 hmem).2 t ⟨ht.1, le_rfl⟩).1
    rw [hQheq 0 h0H, hQheq t (hbH ht)] at h1
    rw [hC, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal
      (ratio_le hαb (hQρ 0 h0H W).1 (hQρ t (hbH ht) _).2 h1 (hρ0 t (hbH ht) _))
  set ψ : (ℝ × Config d N → ℝ≥0∞) → ℕ → Config d N → ℝ≥0∞ := fun φ n W =>
    ∫⁻ t in Icc (0 : ℝ) b, (S n).indicator (fun p => φ (p.1, Y n p.1 p.2)) (t, W) with hψ
  have hψm : ∀ φ : ℝ × Config d N → ℝ≥0∞, Measurable φ → ∀ n, Measurable (ψ φ n) :=
    fun φ hφ n => ((hφ.comp (measurable_fst.prodMk (hYm n))).indicator (hSm n)).lintegral_prod_left'
  have hind_mono : ∀ φ : ℝ × Config d N → ℝ≥0∞, ∀ n n' : ℕ, n ≤ n' → ∀ t, t ≤ H → ∀ W,
      (S n).indicator (fun p => φ (p.1, Y n p.1 p.2)) (t, W) ≤
        (S n').indicator (fun p => φ (p.1, Y n' p.1 p.2)) (t, W) := by
    intro φ n n' hnn t htH W
    by_cases hmem : (t, W) ∈ S n
    · obtain ⟨hmem', heq⟩ := stopSet_mono c hK2 hKb hs Y hY0 hYd hYc Qh θ hnn htH hmem
      rw [indicator_of_mem hmem, indicator_of_mem hmem']
      show φ (t, Y n t W) ≤ φ (t, Y n' t W)
      rw [heq t ⟨(mem_stopSet_iff.1 hmem).1, le_rfl⟩]
    · rw [indicator_of_notMem hmem]; exact zero_le
  have hψmono : ∀ φ : ℝ × Config d N → ℝ≥0∞, ∀ n n' : ℕ, n ≤ n' → ∀ W, ψ φ n W ≤ ψ φ n' W :=
    fun φ n n' hnn W => setLIntegral_mono' measurableSet_Icc fun t ht =>
      hind_mono φ n n' hnn t (ht.2.trans hb.2) W
  set P := volume.withDensity fun Z : Config d N => ENNReal.ofReal (ρ 0 Z) with hP
  have hton : ∀ φ : ℝ × Config d N → ℝ≥0∞, Measurable φ → ∀ n, ∫⁻ W, ψ φ n W ∂P ≤
      C * ∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z, φ (t, Z) * ENNReal.ofReal (ρ t Z) := by
    intro φ hφ n
    rw [hP, lintegral_withDensity_eq_lintegral_mul _ (f := fun Z => ENNReal.ofReal (ρ 0 Z))
      (ENNReal.measurable_ofReal.comp hρ0m) (hψm φ hφ n)]
    simp only [Pi.mul_apply]
    simp_rw [mul_comm (ENNReal.ofReal (ρ 0 _))]
    exact survivor_tonelli hCt (Y n) (hYm n) (fun t ht => hYmp n t (hbH ht)) ρ
      (fun t ht => hρm t (hbH ht)) hρ0m (S n) (hSm n) (hsurv n) φ hφ
  set ê := excessE c K hH Q α with hê_def
  have hê : Measurable ê := measurable_excessE c hK2 hH hQL α
  set Gh : ℝ × Config d N → ℝ≥0∞ := fun p => ENNReal.ofReal (G p) with hGh
  have hGhm : Measurable Gh := ENNReal.measurable_ofReal.comp hG
  set IE := ∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z, ê (t, Z) * ENNReal.ofReal (ρ t Z) with hIE
  set IG := ∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z, Gh (t, Z) * ENNReal.ofReal (ρ t Z) with hIG
  set IA := ∫⁻ Z in A, ENNReal.ofReal (ρ b Z) with hIA
  set D : ℕ → Set (Config d N) := fun n => {W | 1 ≤ ψ ê n W} with hD
  set Gp : ℕ → Set (Config d N) := fun n => {W | ε ≤ ψ Gh n W} with hGp
  set Ap : ℕ → Set (Config d N) := fun n => {W | (b, W) ∈ S n ∧ Y n b W ∈ A} with hAp
  have hDle : ∀ n, P (D n) ≤ C * IE := fun n => by
    refine (meas_ge_le_lintegral_div (hψm ê hê n).aemeasurable one_ne_zero ENNReal.one_ne_top).trans ?_
    rw [div_one]; exact hton ê hê n
  have hGle : ∀ n, P (Gp n) ≤ C * IG / ε := fun n =>
    (meas_ge_le_lintegral_div (hψm Gh hGhm n).aemeasurable hε0 hεt).trans
      (ENNReal.div_le_div_right (hton Gh hGhm n) ε)
  have hAle : ∀ n, P (Ap n) ≤ C * IA := by
    intro n
    have hYb : Measurable (Y n b) := (hYm n).comp (measurable_const.prodMk measurable_id)
    have hAm : MeasurableSet (Ap n) :=
      ((hSm n).preimage (measurable_const.prodMk measurable_id)).inter (hYb hA)
    have hfm : Measurable (A.indicator fun Z => C * ENNReal.ofReal (ρ b Z)) :=
      (measurable_const.mul (ENNReal.measurable_ofReal.comp (hρm b hb))).indicator hA
    rw [hP, withDensity_apply _ hAm]
    calc ∫⁻ W in Ap n, ENNReal.ofReal (ρ 0 W)
        ≤ ∫⁻ W in Ap n, A.indicator (fun Z => C * ENNReal.ofReal (ρ b Z)) (Y n b W) :=
          setLIntegral_mono' hAm fun W hW => by
            rw [indicator_of_mem hW.2]; exact hsurv n b ⟨hb.1, le_rfl⟩ W hW.1
      _ ≤ ∫⁻ W, A.indicator (fun Z => C * ENNReal.ofReal (ρ b Z)) (Y n b W) :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ Z, A.indicator (fun Z => C * ENNReal.ofReal (ρ b Z)) Z :=
          (hYmp n b hb).lintegral_comp hfm
      _ = C * IA := by rw [lintegral_indicator hA, lintegral_const_mul' _ _ hCt]
  have hDmono : Monotone D := fun n n' h W hW => le_trans hW (hψmono ê n n' h W)
  have hGpmono : Monotone Gp := fun n n' h W hW => le_trans hW (hψmono Gh n n' h W)
  have hApmono : Monotone Ap := by
    intro n n' h W hW
    obtain ⟨hmem', heq⟩ := stopSet_mono c hK2 hKb hs Y hY0 hYd hYc Qh θ h hb.2 hW.1
    refine ⟨hmem', ?_⟩
    have := hW.2
    rwa [heq b ⟨hb.1, le_rfl⟩] at this
  have hDU : P (⋃ n, D n) ≤ C * IE := by rw [hDmono.measure_iUnion]; exact iSup_le hDle
  have hGU : P (⋃ n, Gp n) ≤ C * IG / ε := by rw [hGpmono.measure_iUnion]; exact iSup_le hGle
  have hAU : P (⋃ n, Ap n) ≤ C * IA := by rw [hApmono.measure_iUnion]; exact iSup_le hAle
  -- the a.e. chain rule along every level
  set good : Config d N → Prop := fun W => ∀ n : ℕ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 H →
    HasDerivAt (fun u => Q u (Y n u W)) (fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) (t, Y n t W)
      (1, pairField c (truncK ((n : ℝ) + 1) K) (Y n t W))) t with hgood
  have hchain : ∀ᵐ W ∂(volume : Measure (Config d N)), good W :=
    ae_all_iff.2 fun n => ae_hasDerivAt_comp_flow hQL le_rfl hH (hYd n) (hYmp n) (hYc n).continuousOn
  -- bounded breakdown is null
  set η : ℕ → ℝ := fun k => Real.exp (-(3 * m + 1)) * (1 / ((k : ℝ) + 1)) with hη
  have hηpos : ∀ k, 0 < η k := fun k => by positivity
  have hMex : ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) H, ∀ Z, η k ≤ ρ t Z → ‖Z‖ ≤ M :=
    fun k => by
      obtain ⟨M, hM⟩ := hdecay (η k) (hηpos k)
      exact ⟨max M 1, by positivity, fun t ht Z hZ => (hM t ht Z hZ).trans (le_max_left _ _)⟩
  choose M hMpos hMb using hMex
  set Nul : ℕ → Set (Config d N) := fun k => {Z | ∀ n : ℕ,
    (∃ t ∈ Icc (0 : ℝ) b, ¬ IsSep ((n : ℝ) + 1) (Y n t Z)) ∧
      ∀ t ∈ Icc (0 : ℝ) b, (∀ u ∈ Ico (0 : ℝ) t, IsSep ((n : ℝ) + 1) (Y n u Z)) →
        ‖Y n t Z‖ ≤ M k} with hNul_def
  have hNul : ∀ k, volume (Nul k) = 0 := fun k =>
    volume_breakdown_bounded_eq_zero hd (hMpos k) hb.1 Y hY0
      (fun n Z t ht => (hYd n Z t (hbH ht)).mono hbH) (fun n t ht => hYmp n t (hbH ht))
      (fun n => (hYc n).continuousOn)
  -- the inclusion
  have hsub : {W | ¬ SurvivesOn (pairField c K) b W ∨ ∃ z, IsCFSolution (pairField c K) b W z ∧
      (z b ∈ A ∨ ε ≤ ∫⁻ t in Icc (0 : ℝ) b, ENNReal.ofReal (G (t, z t)))} ⊆
      {W | ρ 0 W ≤ 0} ∪ {W | ¬ good W} ∪ (⋃ k, Nul k) ∪ (⋃ n, D n) ∪ (⋃ n, Ap n) ∪
        (⋃ n, Gp n) := by
    intro W hW
    simp only [mem_union, mem_iUnion]
    by_cases hρ : ρ 0 W ≤ 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hρ))))
    push Not at hρ
    by_cases hcg : good W
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hcg))))
    have hQ0 : 0 < Q 0 W := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hρ) (hQρ 0 h0H W).1
    by_cases hdrop : ∃ n : ℕ, ∃ t ∈ Icc (0 : ℝ) b, (∀ u ∈ Ico (0 : ℝ) t, IsSep ((n : ℝ) + 1) (Y n u W)) ∧
        Q t (Y n t W) < θ * Q 0 W
    · obtain ⟨n, hn⟩ := hdrop
      exact Or.inl (Or.inl (Or.inr ⟨n, one_le_of_drop c hK2 hKb hs hH n (Y n) (hYc n) W (hY0 n W) (hYd n W) Q
        hQL hα hb hQ0 (hcg n) hn⟩))
    push Not at hdrop
    rcases hW with hns | ⟨z, hz, hbad⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨k, fun n => ⟨?_, fun t ht hpre => ?_⟩⟩)))
      · by_contra hall
        push Not at hall
        exact hns ⟨_, isCFSolution_of_flow_sep c (hRpos n) K (hY0 n W)
          (fun t ht => (hYd n W t (hbH ht)).mono hbH) hall⟩
      · have h1 := hdrop n t ht hpre
        have hr := ratio_le hαb (hQρ 0 h0H W).1 (hQρ t (hbH ht) _).2 h1 (hρ0 t (hbH ht) _)
        refine hMb k t (hbH ht) _ ?_
        calc η k ≤ Real.exp (-(3 * m + 1)) * ρ 0 W :=
              mul_le_mul_of_nonneg_left hk.le (Real.exp_pos _).le
          _ ≤ Real.exp (-(3 * m + 1)) * (Real.exp (3 * m + 1) * ρ t (Y n t W)) :=
              mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
          _ = ρ t (Y n t W) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · obtain ⟨R₀, hR₀, hsepz⟩ := IsCFSolution.exists_isSep hz
      obtain ⟨n, hn⟩ := exists_nat_ge R₀
      have hRn : R₀ ≤ (n : ℝ) + 1 := by linarith
      have hsepn : ∀ t ∈ Icc (0 : ℝ) b, IsSep ((n : ℝ) + 1) (z t) := fun t ht =>
        IsSep.mono (zero_le_one.trans hR₀) hRn (hsepz t ht)
      obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs (hR1 n)
      obtain ⟨L, hL⟩ := pairField_truncK_lipschitz (N := N) c hL₀
      have heq : EqOn z (fun u => Y n u W) (Icc 0 b) :=
        flow_eqOn_of_isCFSolution c (hRpos n) hL (hY0 n W)
          ((hYc n).comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun t ht => (hYd n W t (hbH ht)).mono hbH) hz hsepn
      have hsepY : ∀ t ∈ Icc (0 : ℝ) b, IsSep ((n : ℝ) + 1) (Y n t W) := fun t ht => by
        have := hsepn t ht
        rwa [heq ht] at this
      have hmemS : ∀ t ∈ Icc (0 : ℝ) b, (t, W) ∈ S n := fun t ht =>
        mem_stopSet_iff.2 ⟨ht.1, fun u hu => by
          have huI : u ∈ Icc (0 : ℝ) b := ⟨hu.1, hu.2.trans ht.2⟩
          refine ⟨?_, hsepY u huI⟩
          show θ * Qh 0 W ≤ Qh u (Y n u W)
          rw [hQheq 0 h0H, hQheq u (hbH huI)]
          exact hdrop n u huI fun v hv => hsepY v ⟨hv.1, hv.2.le.trans huI.2⟩⟩
      have hbb : b ∈ Icc (0 : ℝ) b := ⟨hb.1, le_rfl⟩
      rcases hbad with hA' | hG'
      · refine Or.inl (Or.inr ⟨n, hmemS b hbb, ?_⟩)
        have := heq hbb
        simp only at this
        rwa [← this]
      · refine Or.inr ⟨n, hG'.trans (le_of_eq ?_)⟩
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        rw [indicator_of_mem (hmemS t ht)]
        show ENNReal.ofReal (G (t, z t)) = Gh (t, Y n t W)
        rw [heq ht]
  have hX1 : P {W | ρ 0 W ≤ 0} = 0 := by
    have hm : MeasurableSet {W : Config d N | ρ 0 W ≤ 0} := measurableSet_le hρ0m measurable_const
    rw [hP, withDensity_apply _ hm]
    refine le_antisymm ((setLIntegral_mono' hm fun W hW =>
      (ENNReal.ofReal_eq_zero.2 hW).le).trans (by simp)) zero_le
  have hX2 : P {W | ¬ good W} = 0 :=
    withDensity_absolutelyContinuous _ _ (ae_iff.1 hchain)
  have hX3 : P (⋃ k, Nul k) = 0 :=
    measure_iUnion_null fun k => withDensity_absolutelyContinuous _ _ (hNul k)
  have hIEeq : IE = ∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z,
      ENNReal.ofReal (|logDerivAlong (pairField c K) Q t Z| - α) * ENNReal.ofReal (ρ t Z) :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => by
      simp only [hê_def, excessE_eq c K hH Q α (hbH ht)]
  calc P {W | ¬ SurvivesOn (pairField c K) b W ∨ ∃ z, IsCFSolution (pairField c K) b W z ∧
        (z b ∈ A ∨ ε ≤ ∫⁻ t in Icc (0 : ℝ) b, ENNReal.ofReal (G (t, z t)))}
      ≤ P ({W | ρ 0 W ≤ 0} ∪ {W | ¬ good W} ∪ (⋃ k, Nul k) ∪ (⋃ n, D n) ∪ (⋃ n, Ap n) ∪
        (⋃ n, Gp n)) := measure_mono hsub
    _ ≤ P {W | ρ 0 W ≤ 0} + P {W | ¬ good W} + P (⋃ k, Nul k) + P (⋃ n, D n) + P (⋃ n, Ap n) +
        P (⋃ n, Gp n) := by
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measure_union_le _ _
    _ ≤ 0 + 0 + 0 + C * IE + C * IA + C * IG / ε := by
      rw [hX1, hX2, hX3]
      gcongr
    _ = C * (IE + IA + ε⁻¹ * IG) := by
      rw [div_eq_mul_inv]; ring
    _ = _ := by simp only [hIEeq, hIA, hIG, hGh]

end KineticRiesz.Impl.LaneE.Criterion
