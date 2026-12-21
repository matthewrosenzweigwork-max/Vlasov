module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Convert vanishing integral tests into a uniform tail bound. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct

theorem slow_scale (N : ℕ → ℕ) (hN : ∀ i, i ≤ N i) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ i, 1 < a (N i) * ((i:ℝ)+1) := by
  let K := fun n : ℕ => sInf {i | n ≤ N i}
  have hK (n : ℕ) : n ≤ N (K n) :=
    Nat.sInf_mem (s := {i | n ≤ N i}) ⟨n,hN n⟩
  have hKn (i : ℕ) : K (N i) ≤ i := Nat.sInf_le
    (s := {j | N i ≤ N j}) (show N i ≤ N i from le_rfl)
  have hKt : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_gt_atTop ((Finset.range b).sup N)] with n hn
    by_contra! hc
    have h : N (K n) ≤ (Finset.range b).sup N := Finset.le_sup (Finset.mem_range.mpr hc)
    exact (hn.not_ge ((hK n).trans h))
  refine ⟨fun n => 2 * (1 / ((K n:ℝ)+1)),fun n => by positivity, ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (2:ℝ))).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hKt)
  intro i
  have hki : (K (N i) : ℝ) ≤ i := by exact_mod_cast hKn i
  dsimp only
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div]
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem tail_truncate {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {μ : Measure ℝ}
    {G : Ω → ℝ → ℝ≥0∞} (hm : ∀ z, Measurable (G z)) {a ε : ℝ≥0∞}
    (h : ε < Q {z | 1 < a * ∫⁻ t, G z t ∂μ}) (ha : a ≠ ⊤) :
    ∃ k : ℕ, ε < Q {z | 1 ≤ ∫⁻ t, min (a * G z t) (k:ℝ≥0∞) ∂μ} := by
  let E := fun k : ℕ => {z | 1 ≤ ∫⁻ t, min (a * G z t) (k:ℝ≥0∞) ∂μ}
  have hE : Monotone E := by
    intro i j hij z hz
    exact le_trans hz (lintegral_mono fun t => min_le_min le_rfl (by exact_mod_cast hij))
  have hsub : {z | 1 < a * ∫⁻ t, G z t ∂μ} ⊆ ⋃ k, E k := by
    intro z hz
    have he : a * ∫⁻ t, G z t ∂μ = ⨆ k : ℕ, ∫⁻ t, min (a * G z t) (k:ℝ≥0∞) ∂μ := by
      rw [← lintegral_const_mul' _ _ ha,← lintegral_iSup
        (f := fun k : ℕ => fun t => min (a * G z t) (k:ℝ≥0∞))
        (fun _ => (measurable_const.mul (hm z)).min measurable_const)
        (fun _ _ h t => min_le_min le_rfl (by exact_mod_cast h))]
      apply lintegral_congr
      intro t
      rw [show (⨆ k : ℕ, min (a * G z t) (k:ℝ≥0∞)) =
          (a * G z t) ⊓ (⨆ k : ℕ, (k:ℝ≥0∞)) from (inf_iSup_eq _ _).symm,
        ENNReal.iSup_natCast,inf_top_eq]
    change 1 < a * ∫⁻ t, G z t ∂μ at hz
    rw [he] at hz
    obtain ⟨k,hk⟩ := lt_iSup_iff.mp hz
    exact mem_iUnion.mpr ⟨k,hk.le⟩
  have h' := (tendsto_measure_iUnion_atTop (μ := Q) hE).eventually
    (lt_mem_nhds (h.trans_le (measure_mono hsub)))
  exact h'.exists

theorem tail_lift {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {Q : (n : ℕ) → Measure (Ω n)} {μ : Measure ℝ}
    {G : (n : ℕ) → Ω n → ℝ → ℝ≥0∞} (hm : ∀ n z, Measurable (G n z))
    (htr : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Tendsto a atTop (𝓝 0) →
      ∀ k : ℕ → ℕ, Tendsto (fun n => Q n {z | 1 ≤
        ∫⁻ t, min (ENNReal.ofReal (a n) * G n z t) (k n:ℝ≥0∞) ∂μ}) atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, Q n {z | ENNReal.ofReal M < ∫⁻ t, G n z t ∂μ} ≤ ε := by
  by_contra! h
  have he (i : ℕ) : ∃ n, i ≤ n ∧
      ε < Q n {z | ENNReal.ofReal ((i:ℝ)+1) < ∫⁻ t, G n z t ∂μ} :=
    frequently_atTop.mp (h ((i:ℝ)+1) (by positivity)) i
  choose N hN hbad using he
  obtain ⟨a,ha,hat,haN⟩ := slow_scale N hN
  let E := fun n (k : ℕ) => Q n {z | 1 ≤
        ∫⁻ t, min (ENNReal.ofReal (a n) * G n z t) (k:ℝ≥0∞) ∂μ}
  have hex (n : ℕ) : ∃ k : ℕ, (∃ j : ℕ, ε < E n j) → ε < E n k := by
    by_cases hh : ∃ j : ℕ, ε < E n j
    · exact ⟨hh.choose, fun _ => hh.choose_spec⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose k hk using hex
  have hu := (htr a ha hat k).eventually (gt_mem_nhds hε)
  obtain ⟨i,hi⟩ := eventually_atTop.1 hu
  refine (hi (N i) (hN i)).not_ge (hk (N i) ?_).le
  refine tail_truncate (hm (N i)) ((hbad i).trans_le (measure_mono ?_)) ENNReal.ofReal_ne_top
  intro z hz
  have h1 := (ENNReal.ofReal_lt_ofReal_iff
    (one_pos.trans (haN i))).mpr (haN i)
  rw [ENNReal.ofReal_mul (ha _),ENNReal.ofReal_one] at h1
  exact h1.trans_le (mul_le_mul_of_nonneg_left (le_of_lt hz) bot_le)

#print axioms tail_lift
end KineticRiesz.Pro.Fluct
