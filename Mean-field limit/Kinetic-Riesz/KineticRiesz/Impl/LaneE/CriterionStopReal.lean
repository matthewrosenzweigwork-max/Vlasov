module

public import KineticRiesz.Impl.LaneE.CriterionGronwall

/-!
# prop:criterion, #stopping (real-variable core): the stopping argument along one trajectory (l.995-1013)

Let `u` be Lipschitz on `[a,b]` with `u a > 0`, and suppose a.e. where `u > 0` we have `u' ≥ -(α + e) u`, written as
`ofReal (-u'/u - α) ≤ e`. Here `e = E_{N,m}` along the path and `α = A m`. With `c = u a · exp(-(α(b-a) + 1))`:
if `u` drops below `c` on `[a,b]`, then the integral of `e` over the times where `u ≥ c` on `[a,s]` is at least one.
This is the source's `P(τ ≤ b) ≤ E ∫_a^{b∧τ} E_{N,m}`, with the stopping set `{s : u ≥ c on [a,s]}`. That set is closed
in time, so the integral of `e` cannot jump past one. Consumer: #stopping.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

theorem one_le_lintegral_of_drop {u : ℝ → ℝ} {e : ℝ → ℝ≥0∞} {a b α : ℝ} (hab : a ≤ b)
    (hα : 0 ≤ α) {L : ℝ≥0} (hu : LipschitzOnWith L u (Icc a b)) (he : Measurable e)
    (hd : ∀ᵐ s, s ∈ Ioo a b → 0 < u s → ∃ u', HasDerivAt u u' s ∧
      ENNReal.ofReal (-(u' / u s) - α) ≤ e s)
    (ha : 0 < u a) (hdrop : ∃ t ∈ Icc a b, u t < u a * Real.exp (-(α * (b - a) + 1))) :
    1 ≤ ∫⁻ s in Icc a b,
      {s | ∀ s' ∈ Icc a s, u a * Real.exp (-(α * (b - a) + 1)) ≤ u s'}.indicator e s := by
  set c := u a * Real.exp (-(α * (b - a) + 1)) with hcdef
  have hc0 : 0 < c := mul_pos ha (Real.exp_pos _)
  have hca : c < u a := by
    have : Real.exp (-(α * (b - a) + 1)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    calc c = u a * Real.exp (-(α * (b - a) + 1)) := rfl
      _ < u a * 1 := mul_lt_mul_of_pos_left this ha
      _ = u a := mul_one _
  obtain ⟨t₀, ht₀, hut₀⟩ := hdrop
  set F := {s ∈ Icc a b | u s ≤ c}
  have hFcl : IsClosed F := hu.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hFbdd : BddBelow F := ⟨a, fun x hx => hx.1.1⟩
  have hs₁ := hFcl.csInf_mem ⟨t₀, ht₀, hut₀.le⟩ hFbdd
  set t₁ := sInf F
  have hat₁ : a < t₁ := by
    rcases eq_or_lt_of_le hs₁.1.1 with h | h
    · exfalso; have := hs₁.2; rw [← h] at this; linarith
    · exact h
  have habove : ∀ s ∈ Ico a t₁, c < u s := fun s hs => by
    by_contra hle
    push_neg at hle
    exact absurd (csInf_le hFbdd ⟨⟨hs.1, hs.2.le.trans hs₁.1.2⟩, hle⟩) (not_le.2 hs.2)
  have hpos : ∀ s ∈ Icc a t₁, 0 < u s := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with h | h
    · subst h
      -- u t₁ ≥ c by continuity from the left
      have hne : (𝓝[Ico a t₁] t₁).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hat₁.ne]; exact ⟨hat₁.le, le_rfl⟩)
      have hcont : Tendsto u (𝓝[Ico a t₁] t₁) (𝓝 (u t₁)) :=
        ((hu.continuousOn t₁ hs₁.1).mono fun r hr => ⟨hr.1, hr.2.le.trans hs₁.1.2⟩).tendsto
      have : c ≤ u t₁ := ge_of_tendsto hcont
        (eventually_nhdsWithin_of_forall fun r hr => (habove r hr).le)
      linarith
    · exact hc0.trans (habove s ⟨hs.1, h⟩)
  have hut₁ : u t₁ ≤ c := hs₁.2
  -- the integral of `e` over `[a, t₁]` is at least one
  have hsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc_right hs₁.1.2
  have hkey : 1 ≤ ∫⁻ s in Icc a t₁, e s := by
    by_contra hlt
    push_neg at hlt
    have hfin : ∫⁻ s in Icc a t₁, e s ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
    set g : ℝ → ℝ := fun s => α + (e s).toReal
    have hgi : IntervalIntegrable g volume a t₁ := by
      refine (intervalIntegrable_const).add ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat₁.le]
      exact integrable_toReal_of_lintegral_ne_top he.aemeasurable.restrict hfin
    have hfin_ae : ∀ᵐ s, s ∈ Icc a t₁ → e s ≠ ∞ :=
      (ae_restrict_iff' measurableSet_Icc).1
        ((ae_lt_top' he.aemeasurable.restrict hfin).mono fun s hs => hs.ne)
    have hd' : ∀ᵐ s, s ∈ Ioo a t₁ → ∃ u', HasDerivAt u u' s ∧ -(g s * u s) ≤ u' := by
      filter_upwards [hd, hfin_ae] with s hs hfs hs'
      have hsab : s ∈ Ioo a b := ⟨hs'.1, hs'.2.trans_le hs₁.1.2⟩
      have hus := hpos s ⟨hs'.1.le, hs'.2.le⟩
      obtain ⟨u', hu', hle⟩ := hs hsab hus
      refine ⟨u', hu', ?_⟩
      have h1 : -(u' / u s) - α ≤ (e s).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal (hfs ⟨hs'.1.le, hs'.2.le⟩)).1 hle
      have h2 : -(u' / u s) ≤ g s := by simp only [g]; linarith
      have h3 : -u' ≤ g s * u s := by
        have := mul_le_mul_of_nonneg_right h2 hus.le
        rwa [neg_mul, div_mul_cancel₀ _ hus.ne'] at this
      linarith
    have hlow := le_of_logDeriv_ge_of_pos hat₁.le (hu.mono hsub) hgi hd' hpos
    have hint : ∫ s in a..t₁, g s = α * (t₁ - a) + (∫⁻ s in Icc a t₁, e s).toReal := by
      simp only [g]
      rw [intervalIntegral.integral_add intervalIntegrable_const (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat₁.le]
        exact integrable_toReal_of_lintegral_ne_top he.aemeasurable.restrict hfin),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le hat₁.le,
        ← integral_Icc_eq_integral_Ioc, integral_toReal he.aemeasurable.restrict
          (ae_lt_top' he.aemeasurable.restrict hfin)]
      ring
    rw [hint] at hlow
    have hlt' : (∫⁻ s in Icc a t₁, e s).toReal < 1 := by
      have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      simpa using this
    have hexp : Real.exp (-(α * (b - a) + 1)) < Real.exp (-(α * (t₁ - a) +
        (∫⁻ s in Icc a t₁, e s).toReal)) := by
      refine Real.exp_lt_exp.2 ?_
      have : α * (t₁ - a) ≤ α * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hs₁.1.2]) hα
      linarith
    have := mul_lt_mul_of_pos_left hexp ha
    linarith
  calc (1 : ℝ≥0∞) ≤ ∫⁻ s in Icc a t₁, e s := hkey
    _ = ∫⁻ s in Ico a t₁, e s := (setLIntegral_congr Ico_ae_eq_Icc).symm
    _ = ∫⁻ s in Ico a t₁, {s | ∀ s' ∈ Icc a s, c ≤ u s'}.indicator e s := by
        refine setLIntegral_congr_fun measurableSet_Ico fun s hs => ?_
        rw [indicator_of_mem]
        intro s' hs'
        exact (habove s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩).le
    _ ≤ _ := lintegral_mono_set (Ico_subset_Icc_self.trans hsub)

end KineticRiesz.Impl.LaneE.Criterion
