module

public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Impl.LaneA.ThClassStop
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# th:class TC-10 (l.4449-4466), author A: pair-distance exit probabilities

"For a pair threshold `n^{-a₀}` use a time mesh of spacing `c n^{-a₀}`. Since speeds are bounded up to stopping, an
exit requires a distance at most `2 n^{-a₀}` on the preceding mesh point, or an initial failure. Sum over the
`O(n^γ)` relevant pairs and the mesh points `t_j` strictly before stopping. Using the density bound and treating the
initial time separately gives
`P(exit) ≤ C n^{γ - a₀ p} + C n^γ ∑_{t_j < T} n^{3l} max_{i≠k} ν_{t_j}(D(x_i,x_k) ≤ 2n^{-a₀}) ≲ n^{3l+γ-a₀(p-1)}`."

- `exists_mesh_before`: the deterministic mesh step (an `L`-Lipschitz distance below `ρ` at the stopping time is
  below `ρ + L h` at the preceding mesh point `j h < σ`).
- `exit_measure_le`: the union bound over mesh points and pairs, using the TC-9 law bound at each mesh time.
- `pi_gridDist_le`: `ν_t(D(x_k, x_i) ≤ ρ) ≤ K ρ^{d-q}` under a product of densities (`k ≠ i`), by Fubini over
  coordinate `i` and the small-ball volume bound.
- `exit_prob_le_pi`: the assembly with `h = ρ/L`, giving `|P| K ρ^p + ⌈T L/ρ⌉ |P| c K (2ρ)^p`.
- `exit_prob_pow_le`: the power form `≲ n^{3l+γ-a₀(p-1)}` for `ρ = n^{-a₀}`, `|P| ≤ C_P n^γ`, `c = n^{3l}`.

The hypotheses on the trajectory map `Y`, the stopping time `σ` and the law bound (TC-9) are internal helper
hypotheses, discharged on the th:class chain by the stopping construction of TC-13 (l.4434-4447) and TC-9.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory Set
open scoped ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

/-- The mesh step: if `f` is `L`-Lipschitz on `[0, τ]`, `τ > 0` and `f τ ≤ ρ`, the mesh point `j h` with
`j h < τ ≤ (j+1) h` has `f (j h) ≤ ρ + L h`. -/
theorem exists_mesh_before {f : ℝ → ℝ} {L h τ ρ : ℝ} (hh : 0 < h) (hτ : 0 < τ)
    (hLip : ∀ a ∈ Icc 0 τ, ∀ b ∈ Icc 0 τ, |f a - f b| ≤ L * |a - b|) (hL : 0 ≤ L)
    (hfτ : f τ ≤ ρ) :
    ∃ j : ℕ, (j : ℝ) * h < τ ∧ τ ≤ ((j : ℝ) + 1) * h ∧ f (j * h) ≤ ρ + L * h := by
  set k := ⌈τ / h⌉₊ with hk
  have hpos : 0 < τ / h := div_pos hτ hh
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [hk, Nat.ceil_eq_zero] at h0; linarith)
  have hlt : ((k - 1 : ℕ) : ℝ) < τ / h := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hpos.le]
  have hle : τ / h ≤ (((k - 1 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]; exact Nat.le_ceil _
  refine ⟨k - 1, ?_, ?_, ?_⟩
  · exact (lt_div_iff₀ hh).1 hlt
  · exact (div_le_iff₀ hh).1 hle
  · have hj0 : 0 ≤ ((k - 1 : ℕ) : ℝ) * h := by positivity
    have hjτ : ((k - 1 : ℕ) : ℝ) * h < τ := (lt_div_iff₀ hh).1 hlt
    have hτj : τ ≤ (((k - 1 : ℕ) : ℝ) + 1) * h := (div_le_iff₀ hh).1 hle
    have h1 := hLip _ ⟨hj0, hjτ.le⟩ τ ⟨hτ.le, le_rfl⟩
    have hab : |((k - 1 : ℕ) : ℝ) * h - τ| = τ - ((k - 1 : ℕ) : ℝ) * h := by
      rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    rw [hab] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : L * (τ - ((k - 1 : ℕ) : ℝ) * h) ≤ L * h := mul_le_mul_of_nonneg_left (by linarith) hL
    linarith

/-- One mesh time: `ν₀(σ > t, D_p(Y_t) ≤ r) ≤ c ν_t(D_p ≤ r)` from the TC-9 law bound. -/
theorem measure_stop_le {X P : Type*} [MeasurableSpace X] (ν₀ : Measure X) (Y : ℝ → X → X)
    (σ : X → ℝ) (Dp : P → X → ℝ) (ν : ℝ → Measure X) (c : ℝ≥0∞) (hDp : ∀ p, Measurable (Dp p))
    (hY : ∀ t, AEMeasurable (Y t) (ν₀.restrict {z | t < σ z}))
    (hlaw : ∀ t, 0 ≤ t → (ν₀.restrict {z | t < σ z}).map (Y t) ≤ c • ν t) {t : ℝ} (ht : 0 ≤ t)
    (p : P) (r : ℝ) :
    ν₀ {z | t < σ z ∧ Dp p (Y t z) ≤ r} ≤ c * ν t {x | Dp p x ≤ r} := by
  have hB : MeasurableSet {x | Dp p x ≤ r} := measurableSet_le (hDp p) measurable_const
  calc ν₀ {z | t < σ z ∧ Dp p (Y t z) ≤ r}
      = ν₀ (Y t ⁻¹' {x | Dp p x ≤ r} ∩ {z | t < σ z}) := by
        congr 1; ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]; exact and_comm
    _ ≤ ν₀.restrict {z | t < σ z} (Y t ⁻¹' {x | Dp p x ≤ r}) := Measure.le_restrict_apply _ _
    _ = (ν₀.restrict {z | t < σ z}).map (Y t) {x | Dp p x ≤ r} :=
        (Measure.map_apply_of_aemeasurable (hY t) hB).symm
    _ ≤ (c • ν t) {x | Dp p x ≤ r} := Measure.le_iff'.1 (hlaw t ht) _
    _ = c * ν t {x | Dp p x ≤ r} := by rw [Measure.smul_apply, smul_eq_mul]

/-- **TC-10, union bound.** -/
theorem exit_measure_le {X P : Type*} [MeasurableSpace X] (ν₀ : Measure X) (Y : ℝ → X → X)
    (σ : X → ℝ) (Dp : P → X → ℝ) (ν : ℝ → Measure X) (c : ℝ≥0∞) (hDp : ∀ p, Measurable (Dp p))
    (hY : ∀ t, AEMeasurable (Y t) (ν₀.restrict {z | t < σ z}))
    (hlaw : ∀ t, 0 ≤ t → (ν₀.restrict {z | t < σ z}).map (Y t) ≤ c • ν t)
    (Pairs : Finset P) (E E₀ : Set X) {ρ L h T : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hE : ∀ z ∈ E, z ∈ E₀ ∨ (0 < σ z ∧ σ z ≤ T ∧ ∃ p ∈ Pairs, Dp p (Y (σ z) z) ≤ ρ ∧
      ∀ a ∈ Icc 0 (σ z), ∀ b ∈ Icc 0 (σ z), |Dp p (Y a z) - Dp p (Y b z)| ≤ L * |a - b|)) :
    ν₀ E ≤ ν₀ E₀ + ∑ j ∈ Finset.range ⌈T / h⌉₊, ∑ p ∈ Pairs,
      c * ν ((j : ℝ) * h) {x | Dp p x ≤ ρ + L * h} := by
  have hsub : E ⊆ E₀ ∪ ⋃ j ∈ Finset.range ⌈T / h⌉₊, ⋃ p ∈ Pairs,
      {z | (j : ℝ) * h < σ z ∧ Dp p (Y ((j : ℝ) * h) z) ≤ ρ + L * h} := by
    intro z hz
    rcases hE z hz with h0 | ⟨hσ0, hσT, p, hp, hD, hLip⟩
    · exact Or.inl h0
    · right
      obtain ⟨j, hj1, -, hj3⟩ := exists_mesh_before (f := fun t => Dp p (Y t z)) hh hσ0 hLip hL hD
      simp only [mem_iUnion, Finset.mem_range]
      refine ⟨j, ?_, p, hp, hj1, hj3⟩
      exact Nat.lt_ceil.2 ((lt_div_iff₀ hh).2 (lt_of_lt_of_le hj1 hσT))
  calc ν₀ E ≤ ν₀ (E₀ ∪ ⋃ j ∈ Finset.range ⌈T / h⌉₊, ⋃ p ∈ Pairs,
        {z | (j : ℝ) * h < σ z ∧ Dp p (Y ((j : ℝ) * h) z) ≤ ρ + L * h}) := measure_mono hsub
    _ ≤ ν₀ E₀ + ν₀ (⋃ j ∈ Finset.range ⌈T / h⌉₊, ⋃ p ∈ Pairs,
        {z | (j : ℝ) * h < σ z ∧ Dp p (Y ((j : ℝ) * h) z) ≤ ρ + L * h}) := measure_union_le _ _
    _ ≤ ν₀ E₀ + ∑ j ∈ Finset.range ⌈T / h⌉₊, ν₀ (⋃ p ∈ Pairs,
        {z | (j : ℝ) * h < σ z ∧ Dp p (Y ((j : ℝ) * h) z) ≤ ρ + L * h}) :=
        add_le_add le_rfl (measure_biUnion_finset_le _ _)
    _ ≤ ν₀ E₀ + ∑ j ∈ Finset.range ⌈T / h⌉₊, ∑ p ∈ Pairs,
        ν₀ {z | (j : ℝ) * h < σ z ∧ Dp p (Y ((j : ℝ) * h) z) ≤ ρ + L * h} :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _)
    _ ≤ _ := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => ?_)
        exact measure_stop_le ν₀ Y σ Dp ν c hDp hY hlaw (by positivity) p _

/-- **TC-10, small balls under a product of densities.** For `k ≠ i`,
`ν(D(x_k, x_i) ≤ ρ) ≤ K ρ^{d-q}`. -/
theorem pi_gridDist_le {d q n : ℕ} (hq : 2 * q ≤ d) (f : Fin n → Phase d → ℝ)
    (hfm : ∀ j, Measurable (f j)) [∀ j, IsProbabilityMeasure (densMeas (f j))] {M R Rr ρ : ℝ}
    (hM : 0 ≤ M) (hRr : 0 ≤ Rr) (hfM : ∀ j y, f j y ≤ M) (hfR : ∀ j y, f j y ≠ 0 → ‖y.2‖ ≤ R)
    (hrad : ∀ j y, f j y ≠ 0 → ∀ l, planeRadius q hq l y.1 ≤ Rr) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (k i : Fin n) (hik : k ≠ i) :
    Measure.pi (fun j => densMeas (f j)) {Z | gridDist q hq (Z k).1 (Z i).1 ≤ ρ} ≤
      ENNReal.ofReal (M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) *
        (volume (Metric.closedBall (0 : Pos d) R)).toReal * ρ ^ (d - q)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hik
  have hmp := measurePreserving_piFinSuccAbove (fun j => densMeas (f j)) i
  set S' : Set (Phase d × (Fin m → Phase d)) := {p | gridDist q hq (p.2 k').1 p.1.1 ≤ ρ} with hS'
  have hc : Continuous fun p : Phase d × (Fin m → Phase d) => gridDist q hq (p.2 k').1 p.1.1 :=
    (continuous_gridDist q hq).comp
      (((continuous_apply k').comp continuous_snd).fst.prodMk continuous_fst.fst)
  have hS'm : MeasurableSet S' := measurableSet_le hc.measurable measurable_const
  have hpre : {Z : Fin (m + 1) → Phase d | gridDist q hq (Z (i.succAbove k')).1 (Z i).1 ≤ ρ} =
      (MeasurableEquiv.piFinSuccAbove (fun _ => Phase d) i) ⁻¹' S' := by
    ext Z; simp [hS', MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.removeNth]
  rw [hpre, hmp.measure_preimage hS'm.nullMeasurableSet, Measure.prod_apply_symm hS'm]
  have hae : ∀ᵐ rest ∂(Measure.pi fun j => densMeas (f (i.succAbove j))),
      f (i.succAbove k') (rest k') ≠ 0 := by
    have h1 : ∀ᵐ y ∂(densMeas (f (i.succAbove k'))), f (i.succAbove k') y ≠ 0 :=
      ae_densMeas_of (hfm _) (fun z hz => hz)
    exact (Measure.tendsto_eval_ae_ae (μ := fun j => densMeas (f (i.succAbove j))) (i := k')).eventually h1
  refine le_trans (lintegral_mono_ae (hae.mono fun rest hr =>
    densMeas_gridDist_le q hq (rest k').1 hRr (hrad _ _ hr) hM (hfm i) (hfM i) (hfR i) hρ hρ1)) ?_
  rw [lintegral_const, measure_univ, mul_one]


/-- The small-ball constant `K₀ = M (4π(R_r+1))^q 2^{d-2q} |B_R|` of `densMeas_gridDist_le`. -/
noncomputable def sbConst (d q : ℕ) (M Rr R : ℝ) : ℝ :=
  M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)) * (volume (Metric.closedBall (0 : Pos d) R)).toReal

theorem sbConst_nonneg (d q : ℕ) {M : ℝ} (Rr R : ℝ) (hM : 0 ≤ M) (hRr : 0 ≤ Rr) :
    0 ≤ sbConst d q M Rr R := by
  unfold sbConst; have := Real.pi_pos; positivity

/-- **TC-10, assembly at a product of densities.** Pair thresholds `ρ`, mesh `h = ρ/L`
(`L` bounds the rate of change of the pair distances up to stopping), the TC-9 law bound with factor `c`. -/
theorem exit_prob_le_pi {d q n : ℕ} (hq : 2 * q ≤ d) (f : ℝ → Fin n → Phase d → ℝ)
    (hfm : ∀ t j, Measurable (f t j)) (hprob : ∀ t j, IsProbabilityMeasure (densMeas (f t j)))
    {M R Rr : ℝ} (hM : 0 ≤ M) (hRr : 0 ≤ Rr) (hfM : ∀ t j y, f t j y ≤ M)
    (hfR : ∀ t j y, f t j y ≠ 0 → ‖y.2‖ ≤ R)
    (hrad : ∀ t j y, f t j y ≠ 0 → ∀ l, planeRadius q hq l y.1 ≤ Rr)
    (Pairs : Finset (Fin n × Fin n)) (hPairs : ∀ p ∈ Pairs, p.1 ≠ p.2)
    (Y : ℝ → (Fin n → Phase d) → (Fin n → Phase d)) (σ : (Fin n → Phase d) → ℝ)
    (hY : ∀ t, AEMeasurable (Y t) ((Measure.pi fun j => densMeas (f 0 j)).restrict {z | t < σ z}))
    (c : ℝ≥0∞) (hlaw : ∀ t, 0 ≤ t →
      ((Measure.pi fun j => densMeas (f 0 j)).restrict {z | t < σ z}).map (Y t) ≤
        c • Measure.pi fun j => densMeas (f t j))
    (E : Set (Fin n → Phase d)) {ρ L T : ℝ} (hρ : 0 < ρ) (hρ1 : 2 * ρ ≤ 1) (hL : 0 < L)
    (hE : ∀ z ∈ E, (∃ p ∈ Pairs, gridDist q hq (z p.1).1 (z p.2).1 ≤ ρ) ∨
      (0 < σ z ∧ σ z ≤ T ∧ ∃ p ∈ Pairs, gridDist q hq (Y (σ z) z p.1).1 (Y (σ z) z p.2).1 ≤ ρ ∧
        ∀ a ∈ Icc 0 (σ z), ∀ b ∈ Icc 0 (σ z),
          |gridDist q hq (Y a z p.1).1 (Y a z p.2).1 - gridDist q hq (Y b z p.1).1 (Y b z p.2).1| ≤
            L * |a - b|)) :
    Measure.pi (fun j => densMeas (f 0 j)) E ≤
      (Pairs.card : ℝ≥0∞) * ENNReal.ofReal (sbConst d q M Rr R * ρ ^ (d - q)) +
        (⌈T * L / ρ⌉₊ : ℝ≥0∞) * ((Pairs.card : ℝ≥0∞) *
          (c * ENNReal.ofReal (sbConst d q M Rr R * (2 * ρ) ^ (d - q)))) := by
  classical
  set Dp : Fin n × Fin n → (Fin n → Phase d) → ℝ := fun p Z => gridDist q hq (Z p.1).1 (Z p.2).1
    with hDp_def
  have hDp : ∀ p, Measurable (Dp p) := by
    intro p
    have hc : Continuous (Dp p) := (continuous_gridDist q hq).comp
      (((continuous_apply p.1).fst).prodMk ((continuous_apply p.2).fst))
    exact hc.measurable
  set E₀ : Set (Fin n → Phase d) := ⋃ p ∈ Pairs, {z | Dp p z ≤ ρ} with hE₀
  have hmain := exit_measure_le (Measure.pi fun j => densMeas (f 0 j)) Y σ Dp
    (fun t => Measure.pi fun j => densMeas (f t j)) c hDp hY hlaw Pairs E E₀
    (ρ := ρ) (L := L) (h := ρ / L) (T := T) (div_pos hρ hL) hL.le (fun z hz => by
      rcases hE z hz with ⟨p, hp, hD⟩ | h2
      · left; exact mem_iUnion₂.2 ⟨p, hp, hD⟩
      · right; exact h2)
  have hLh : ρ + L * (ρ / L) = 2 * ρ := by field_simp; ring
  have hTh : T / (ρ / L) = T * L / ρ := div_div_eq_mul_div T ρ L
  rw [hLh, hTh] at hmain
  have hball : ∀ t, ∀ p ∈ Pairs, ∀ r, 0 ≤ r → r ≤ 1 →
      Measure.pi (fun j => densMeas (f t j)) {x | Dp p x ≤ r} ≤
        ENNReal.ofReal (sbConst d q M Rr R * r ^ (d - q)) := by
    intro t p hp r hr0 hr1
    have := hprob t
    exact pi_gridDist_le hq (f t) (hfm t) hM hRr (hfM t) (hfR t) (hrad t) hr0 hr1 p.1 p.2 (hPairs p hp)
  refine hmain.trans (add_le_add ?_ ?_)
  · calc Measure.pi (fun j => densMeas (f 0 j)) E₀
        ≤ ∑ p ∈ Pairs, Measure.pi (fun j => densMeas (f 0 j)) {z | Dp p z ≤ ρ} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ Pairs, ENNReal.ofReal (sbConst d q M Rr R * ρ ^ (d - q)) :=
          Finset.sum_le_sum fun p hp => hball 0 p hp ρ hρ.le (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · calc ∑ j ∈ Finset.range ⌈T * L / ρ⌉₊, ∑ p ∈ Pairs,
          c * Measure.pi (fun i => densMeas (f ((j : ℝ) * (ρ / L)) i)) {x | Dp p x ≤ 2 * ρ}
        ≤ ∑ _j ∈ Finset.range ⌈T * L / ρ⌉₊, ∑ _p ∈ Pairs,
          c * ENNReal.ofReal (sbConst d q M Rr R * (2 * ρ) ^ (d - q)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p hp =>
            mul_le_mul' le_rfl (hball _ p hp (2 * ρ) (by linarith) hρ1)
      _ = _ := by rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]

theorem natCast_mul_ofReal (k : ℕ) {x : ℝ} (_hx : 0 ≤ x) :
    (k : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (k * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

/-- **TC-10, power form (l.4459-4464).** With `ρ = n^{-a₀}`, `|P| ≤ C_P n^γ` and `c = n^{3l}`, the bound of
`exit_prob_le_pi` is `≤ C_P K₀ (1 + (TL+1) 2^p) n^{3l+γ-a₀(p-1)}`. -/
theorem exit_prob_pow_le {n a₀ γ l T L Cp K0 : ℝ} (hn : 1 ≤ n) (ha₀ : 0 ≤ a₀) (hl : 0 ≤ l)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hK0 : 0 ≤ K0) (p : ℕ) (card : ℕ) (hcard : (card : ℝ) ≤ Cp * n ^ γ) :
    (card : ℝ≥0∞) * ENNReal.ofReal (K0 * (n ^ (-a₀)) ^ p) +
        (⌈T * L / n ^ (-a₀)⌉₊ : ℝ≥0∞) * ((card : ℝ≥0∞) *
          (ENNReal.ofReal (n ^ (3 * l)) * ENNReal.ofReal (K0 * (2 * n ^ (-a₀)) ^ p))) ≤
      ENNReal.ofReal (Cp * K0 * (1 + (T * L + 1) * 2 ^ p) * n ^ (3 * l + γ - a₀ * ((p : ℝ) - 1))) := by
  have hn0 : 0 < n := by linarith
  set e : ℝ := n ^ (-a₀) with he_def
  have he : 0 < e := Real.rpow_pos_of_pos hn0 _
  set J : ℕ := ⌈T * L / e⌉₊
  have hCc : 0 ≤ n ^ (3 * l) := (Real.rpow_pos_of_pos hn0 _).le
  have h1 : 0 ≤ K0 * e ^ p := mul_nonneg hK0 (pow_nonneg he.le p)
  have h2 : 0 ≤ K0 * (2 * e) ^ p := mul_nonneg hK0 (pow_nonneg (by positivity) p)
  have h3 : 0 ≤ n ^ (3 * l) * (K0 * (2 * e) ^ p) := mul_nonneg hCc h2
  have h4 : 0 ≤ (card : ℝ) * (n ^ (3 * l) * (K0 * (2 * e) ^ p)) := mul_nonneg (Nat.cast_nonneg _) h3
  rw [← ENNReal.ofReal_mul hCc, natCast_mul_ofReal card h1, natCast_mul_ofReal card h3,
    natCast_mul_ofReal J h4, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) h1)
      (mul_nonneg (Nat.cast_nonneg _) h4)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- real arithmetic
  set A : ℝ := n ^ γ
  set B : ℝ := n ^ a₀
  set Cc : ℝ := n ^ (3 * l)
  set Ep : ℝ := n ^ (-(a₀ * p))
  have hA : 0 ≤ A := (Real.rpow_pos_of_pos hn0 _).le
  have hB1 : 1 ≤ B := Real.one_le_rpow hn ha₀
  have hCc1 : 1 ≤ Cc := Real.one_le_rpow hn (by positivity)
  have hEp : 0 ≤ Ep := (Real.rpow_pos_of_pos hn0 _).le
  have hep : e ^ p = Ep := by
    rw [he_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; ring
  have heinv : T * L / e = T * L * B := by
    rw [he_def, Real.rpow_neg hn0.le, div_inv_eq_mul]
  have hJ : (J : ℝ) ≤ (T * L + 1) * B := by
    have hJ1 : (J : ℝ) ≤ T * L / e + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    rw [heinv] at hJ1
    nlinarith
  have hpow : n ^ (3 * l + γ - a₀ * ((p : ℝ) - 1)) = Cc * A * B * Ep := by
    rw [show 3 * l + γ - a₀ * ((p : ℝ) - 1) = 3 * l + γ + a₀ + -(a₀ * p) by ring,
      Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]
  have hcardA : (card : ℝ) ≤ Cp * A := hcard
  have hCp : 0 ≤ Cp * A := (Nat.cast_nonneg card).trans hcardA
  rw [hpow, mul_pow, hep]
  have t1 : (card : ℝ) * (K0 * Ep) ≤ Cp * A * K0 * Ep * (Cc * B) := by
    have : (card : ℝ) * (K0 * Ep) ≤ Cp * A * (K0 * Ep) :=
      mul_le_mul_of_nonneg_right hcardA (mul_nonneg hK0 hEp)
    have h1' : Cp * A * (K0 * Ep) ≤ Cp * A * (K0 * Ep) * (Cc * B) :=
      le_mul_of_one_le_right (mul_nonneg hCp (mul_nonneg hK0 hEp)) (one_le_mul_of_one_le_of_one_le hCc1 hB1)
    linarith
  have t2 : (J : ℝ) * ((card : ℝ) * (Cc * (K0 * (2 ^ p * Ep)))) ≤
      (T * L + 1) * B * (Cp * A * (Cc * (K0 * (2 ^ p * Ep)))) := by
    have hX : 0 ≤ Cc * (K0 * (2 ^ p * Ep)) := by positivity
    exact mul_le_mul hJ (mul_le_mul_of_nonneg_right hcardA hX) (mul_nonneg (Nat.cast_nonneg _) hX)
      (by positivity)
  calc (card : ℝ) * (K0 * Ep) + (J : ℝ) * ((card : ℝ) * (Cc * (K0 * (2 ^ p * Ep))))
      ≤ Cp * A * K0 * Ep * (Cc * B) + (T * L + 1) * B * (Cp * A * (Cc * (K0 * (2 ^ p * Ep)))) :=
        add_le_add t1 t2
    _ = Cp * K0 * (1 + (T * L + 1) * 2 ^ p) * (Cc * A * B * Ep) := by ring

end KineticRiesz.Impl.LaneA.ThClass
