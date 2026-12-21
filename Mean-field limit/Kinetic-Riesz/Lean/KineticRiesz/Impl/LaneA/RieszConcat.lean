module

public import KineticRiesz.Impl.LaneA.RieszUniqOsgood

/-!
# A: restart / concatenation of rough Riesz characteristic solutions (R3 node N4, G's condition C2)

If `Φ` solves on `[0, T₁]` for `f₀`, the time-`T₁` pushforward has density `f₁`, and `Ψ` solves on `[0, h]`
for `f₁`, then `t ↦ Φ t` (for `t ≤ T₁`), `t ↦ Ψ (t - T₁) ∘ Φ T₁` (for `t > T₁`) solves on `[0, T₁ + h]` for `f₀`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- Concatenation of a flow `Φ` up to time `T₁` with a flow `Ψ` restarted at time `T₁`. -/
@[expose] noncomputable def concatFlow {d : ℕ} (T₁ : ℝ) (Φ Ψ : ℝ → Phase d → Phase d) :
    ℝ → Phase d → Phase d :=
  fun t z => if t ≤ T₁ then Φ t z else Ψ (t - T₁) (Φ T₁ z)

theorem rieszCharSol_zero {d : ℕ} {s : ℝ} {f : Phase d → ℝ} {T : ℝ} {Ψ : ℝ → Phase d → Phase d}
    (h : IsRieszCharSol s f T Ψ) (hT : 0 ≤ T) : Ψ 0 = id := by
  funext z
  rw [h.flow_eq z 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, add_zero]; rfl

theorem concatFlow_of_le {d : ℕ} {T₁ : ℝ} {Φ Ψ : ℝ → Phase d → Phase d} {t : ℝ} (ht : t ≤ T₁) :
    concatFlow T₁ Φ Ψ t = Φ t := by
  funext z; unfold concatFlow; beta_reduce; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]

theorem concatFlow_of_ge {d : ℕ} {T₁ : ℝ} {Φ Ψ : ℝ → Phase d → Phase d} (hΨ0 : Ψ 0 = id) {t : ℝ}
    (ht : T₁ ≤ t) : concatFlow T₁ Φ Ψ t = Ψ (t - T₁) ∘ Φ T₁ := by
  funext z
  unfold concatFlow; beta_reduce
  by_cases h : t ≤ T₁
  · have : t = T₁ := le_antisymm h ht
    subst this
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), sub_self, hΨ0]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl

theorem pushDensity_concat_of_le {d : ℕ} (f₀ : Phase d → ℝ) {T₁ : ℝ} {Φ Ψ : ℝ → Phase d → Phase d}
    {t : ℝ} (ht : t ≤ T₁) : pushDensity f₀ (concatFlow T₁ Φ Ψ) t = pushDensity f₀ Φ t :=
  pushDensity_congr f₀ (concatFlow_of_le ht)

theorem pushDensity_concat_of_ge {d : ℕ} {f₀ f₁ : Phase d → ℝ} {T₁ : ℝ} {Φ Ψ : ℝ → Phase d → Phase d}
    (hΨ0 : Ψ 0 = id) (hΦm : Measurable (Φ T₁))
    (hf₁ : pushDensity f₀ Φ T₁ = volume.withDensity (fun z => ENNReal.ofReal (f₁ z)))
    {t : ℝ} (ht : T₁ ≤ t) (hΨm : Measurable (Ψ (t - T₁))) :
    pushDensity f₀ (concatFlow T₁ Φ Ψ) t = pushDensity f₁ Ψ (t - T₁) := by
  have e := concatFlow_of_ge (Φ := Φ) hΨ0 ht
  unfold pushDensity at hf₁ ⊢
  rw [e, ← Measure.map_map hΨm hΦm, hf₁]

section main

variable {d : ℕ} {s : ℝ} {f₀ f₁ : Phase d → ℝ} {T₁ h : ℝ} {Φ Ψ : ℝ → Phase d → Phase d}

theorem rieszVF_concat_of_le {u : ℝ} (hu : u ≤ T₁) (z : Phase d) :
    rieszVF s f₀ (concatFlow T₁ Φ Ψ) z u = rieszVF s f₀ Φ z u := by
  unfold rieszVF
  rw [pushDensity_concat_of_le f₀ hu, concatFlow_of_le hu]

theorem rieszVF_concat_of_ge (hΨ0 : Ψ 0 = id) (hΦm : Measurable (Φ T₁))
    (hf₁ : pushDensity f₀ Φ T₁ = volume.withDensity (fun z => ENNReal.ofReal (f₁ z)))
    {u : ℝ} (hu : T₁ ≤ u) (hΨm : Measurable (Ψ (u - T₁))) (z : Phase d) :
    rieszVF s f₀ (concatFlow T₁ Φ Ψ) z u = rieszVF s f₁ Ψ (Φ T₁ z) (u - T₁) := by
  unfold rieszVF
  rw [pushDensity_concat_of_ge hΨ0 hΦm hf₁ hu hΨm, concatFlow_of_ge hΨ0 hu]; rfl

/-- **N4 (C2).** Restart / concatenation of rough Riesz characteristic solutions. -/
theorem rieszCharSol_concat (hT₁ : 0 ≤ T₁) (hΦ : IsRieszCharSol s f₀ T₁ Φ)
    (hf₁ : pushDensity f₀ Φ T₁ = volume.withDensity (fun z => ENNReal.ofReal (f₁ z)))
    (hΨ : IsRieszCharSol s f₁ h Ψ) :
    IsRieszCharSol s f₀ (T₁ + h) (concatFlow T₁ Φ Ψ) := by
  have hΦc : Continuous (Φ T₁) := rieszCharSol_continuous_slice hΦ ⟨hT₁, le_rfl⟩
  have hΦm := hΦc.measurable
  -- facts valid at times `t ∈ [T₁, T₁ + h]`
  have hτ : ∀ {t}, t ∈ Icc 0 (T₁ + h) → T₁ ≤ t → t - T₁ ∈ Icc 0 h := fun ht h1 =>
    ⟨by linarith, by linarith [ht.2]⟩
  have hΨ0 : ∀ {t}, t ∈ Icc 0 (T₁ + h) → T₁ ≤ t → Ψ 0 = id := fun ht h1 =>
    rieszCharSol_zero hΨ ((hτ ht h1).1.trans (hτ ht h1).2)
  have hΨm : ∀ {t}, t ∈ Icc 0 (T₁ + h) → T₁ ≤ t → Measurable (Ψ (t - T₁)) := fun ht h1 =>
    (rieszCharSol_continuous_slice hΨ (hτ ht h1)).measurable
  have hpush : ∀ {t}, (ht : t ∈ Icc 0 (T₁ + h)) → (h1 : T₁ ≤ t) →
      pushDensity f₀ (concatFlow T₁ Φ Ψ) t = pushDensity f₁ Ψ (t - T₁) := fun ht h1 =>
    pushDensity_concat_of_ge (hΨ0 ht h1) hΦm hf₁ h1 (hΨm ht h1)
  -- the vector field on `[T₁, t]`
  have hvf2 : ∀ z, ∀ {t}, t ∈ Icc 0 (T₁ + h) → T₁ ≤ t → ∀ u ∈ Icc T₁ t,
      rieszVF s f₀ (concatFlow T₁ Φ Ψ) z u = rieszVF s f₁ Ψ (Φ T₁ z) (u - T₁) := by
    intro z t ht h1 u hu
    have hu' : u ∈ Icc 0 (T₁ + h) := ⟨hT₁.trans hu.1, hu.2.trans ht.2⟩
    exact rieszVF_concat_of_ge (hΨ0 ht h1) hΦm hf₁ hu.1 (hΨm hu' hu.1) z
  -- interval integrability, split at `T₁`
  have hint1 : ∀ z, ∀ {t}, t ∈ Icc 0 T₁ →
      IntervalIntegrable (rieszVF s f₀ (concatFlow T₁ Φ Ψ) z) volume 0 t := by
    intro z t ht
    refine (hΦ.field_integrable z t ht).congr (fun u hu => ?_)
    rw [uIoc_of_le ht.1] at hu
    exact (rieszVF_concat_of_le (hu.2.trans ht.2) z).symm
  have hint2 : ∀ z, ∀ {t}, (ht : t ∈ Icc 0 (T₁ + h)) → T₁ ≤ t →
      IntervalIntegrable (rieszVF s f₀ (concatFlow T₁ Φ Ψ) z) volume T₁ t := by
    intro z t ht h1
    have hI := (hΨ.field_integrable (Φ T₁ z) (t - T₁) (hτ ht h1)).comp_sub_right T₁
    rw [zero_add, sub_add_cancel] at hI
    refine hI.congr (fun u hu => ?_)
    rw [uIoc_of_le h1] at hu
    exact (hvf2 z ht h1 u ⟨hu.1.le, hu.2⟩).symm
  have hint : ∀ z, ∀ t ∈ Icc 0 (T₁ + h),
      IntervalIntegrable (rieszVF s f₀ (concatFlow T₁ Φ Ψ) z) volume 0 t := by
    intro z t ht
    by_cases h1 : t ≤ T₁
    · exact hint1 z ⟨ht.1, h1⟩
    · push Not at h1
      exact (hint1 z ⟨hT₁, le_rfl⟩).trans (hint2 z ht h1.le)
  obtain ⟨R₁, hR₁⟩ := hΦ.density_bound
  obtain ⟨R₂, hR₂⟩ := hΨ.density_bound
  refine
    { flow_continuous := ?_
      force_integrable := ?_
      field_integrable := hint
      flow_eq := ?_
      density_bound := ⟨max R₁ R₂, ?_⟩
      lip_force := ?_ }
  · -- continuity, on the two closed pieces
    have hsub : Icc 0 (T₁ + h) ×ˢ (univ : Set (Phase d)) ⊆
        (Icc 0 T₁ ×ˢ univ) ∪ (Icc T₁ (T₁ + h) ×ˢ univ) := by
      rintro ⟨t, z⟩ ⟨ht, -⟩
      by_cases h1 : t ≤ T₁
      · exact Or.inl ⟨⟨ht.1, h1⟩, mem_univ _⟩
      · exact Or.inr ⟨⟨(not_le.1 h1).le, ht.2⟩, mem_univ _⟩
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)) hsub
    · refine hΦ.flow_continuous.congr (fun p hp => ?_)
      change concatFlow T₁ Φ Ψ p.1 p.2 = Φ p.1 p.2
      rw [concatFlow_of_le hp.1.2]
    · have hg : ContinuousOn (fun p : ℝ × Phase d => Function.uncurry Ψ (p.1 - T₁, Φ T₁ p.2))
          (Icc T₁ (T₁ + h) ×ˢ univ) := by
        refine hΨ.flow_continuous.comp
          ((continuous_fst.sub continuous_const).prodMk (hΦc.comp continuous_snd)).continuousOn ?_
        rintro ⟨t, z⟩ ⟨ht, -⟩
        exact ⟨⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩, mem_univ _⟩
      refine hg.congr (fun p hp => ?_)
      have hp0 : p.1 ∈ Icc 0 (T₁ + h) := ⟨hT₁.trans hp.1.1, hp.1.2⟩
      change concatFlow T₁ Φ Ψ p.1 p.2 = Ψ (p.1 - T₁) (Φ T₁ p.2)
      rw [concatFlow_of_ge (hΨ0 hp0 hp.1.1) hp.1.1]; rfl
  · intro t ht x
    by_cases h1 : t ≤ T₁
    · rw [pushDensity_concat_of_le f₀ h1]; exact hΦ.force_integrable t ⟨ht.1, h1⟩ x
    · rw [hpush ht (not_le.1 h1).le]
      exact hΨ.force_integrable _ (hτ ht (not_le.1 h1).le) x
  · intro z t ht
    by_cases h1 : t ≤ T₁
    · change concatFlow T₁ Φ Ψ t z = z + ∫ u in (0 : ℝ)..t, rieszVF s f₀ (concatFlow T₁ Φ Ψ) z u
      rw [concatFlow_of_le h1, intervalIntegral.integral_congr (g := rieszVF s f₀ Φ z) (fun u hu => by
        rw [uIcc_of_le ht.1] at hu
        exact rieszVF_concat_of_le (hu.2.trans h1) z)]
      exact hΦ.flow_eq z t ⟨ht.1, h1⟩
    · push Not at h1
      change concatFlow T₁ Φ Ψ t z = z + ∫ u in (0 : ℝ)..t, rieszVF s f₀ (concatFlow T₁ Φ Ψ) z u
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint1 z ⟨hT₁, le_rfl⟩)
        (hint2 z ht h1.le)]
      have e1 : ∫ u in (0 : ℝ)..T₁, rieszVF s f₀ (concatFlow T₁ Φ Ψ) z u =
          ∫ u in (0 : ℝ)..T₁, rieszVF s f₀ Φ z u :=
        intervalIntegral.integral_congr (fun u hu => by
          rw [uIcc_of_le hT₁] at hu
          exact rieszVF_concat_of_le hu.2 z)
      have e2 : ∫ u in T₁..t, rieszVF s f₀ (concatFlow T₁ Φ Ψ) z u =
          ∫ u in (0 : ℝ)..(t - T₁), rieszVF s f₁ Ψ (Φ T₁ z) u := by
        rw [intervalIntegral.integral_congr (g := fun u => rieszVF s f₁ Ψ (Φ T₁ z) (u - T₁))
          (fun u hu => by
            rw [uIcc_of_le h1.le] at hu
            exact hvf2 z ht h1.le u hu),
          intervalIntegral.integral_comp_sub_right, sub_self]
      have hE1 : Φ T₁ z = z + ∫ u in (0 : ℝ)..T₁, rieszVF s f₀ Φ z u :=
        hΦ.flow_eq z T₁ ⟨hT₁, le_rfl⟩
      have hE2 : Ψ (t - T₁) (Φ T₁ z) = Φ T₁ z + ∫ u in (0 : ℝ)..(t - T₁), rieszVF s f₁ Ψ (Φ T₁ z) u :=
        hΨ.flow_eq (Φ T₁ z) (t - T₁) (hτ ht h1.le)
      rw [e1, e2, concatFlow_of_ge (hΨ0 ht h1.le) h1.le]
      change Ψ (t - T₁) (Φ T₁ z) = _
      rw [hE2, hE1, add_assoc]
  · have hle : ∀ (R₀ : ℝ≥0), R₀ ≤ max R₁ R₂ → ∀ μ : Measure (Pos d), μ ≤ (R₀ : ℝ≥0∞) • volume →
        μ ≤ (max R₁ R₂ : ℝ≥0∞) • volume := by
      intro R₀ hR₀ μ hμ
      refine hμ.trans (Measure.le_iff'.2 (fun A => ?_))
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast hR₀) le_rfl
    intro t ht
    by_cases h1 : t ≤ T₁
    · rw [pushDensity_concat_of_le f₀ h1]
      exact hle R₁ (le_max_left _ _) _ (hR₁ t ⟨ht.1, h1⟩)
    · rw [hpush ht (not_le.1 h1).le]
      exact hle R₂ (le_max_right _ _) _ (hR₂ _ (hτ ht (not_le.1 h1).le))
  · intro hs
    obtain ⟨L₁, hL₁⟩ := hΦ.lip_force hs
    obtain ⟨L₂, hL₂⟩ := hΨ.lip_force hs
    refine ⟨max L₁ L₂, fun t ht => ?_⟩
    by_cases h1 : t ≤ T₁
    · rw [pushDensity_concat_of_le f₀ h1]
      exact (hL₁ t ⟨ht.1, h1⟩).weaken (le_max_left _ _)
    · rw [hpush ht (not_le.1 h1).le]
      exact (hL₂ _ (hτ ht (not_le.1 h1).le)).weaken (le_max_right _ _)

end main

end KineticRiesz.LaneA
